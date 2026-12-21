"""Temporary, source-derived metadata for completed source-only packages."""
import atexit
import hashlib
import json
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

METADATA = ('ISABELLE_GOALS.tsv', 'ISABELLE_FILES.tsv', 'GENERATION_TOOL.json')
ROOT = Path(__file__).resolve().parents[3]
_factories = {}
_views = {}
_temporary = []


def _cleanup():
    for temporary in reversed(_temporary):
        temporary.cleanup()
    _temporary.clear()


def reset():
    _cleanup()
    _views.clear()


atexit.register(_cleanup)


def snapshot(directory):
    result = {}
    for parent in (directory, *directory.parents):
        if parent.is_symlink() or getattr(parent, 'is_junction', lambda: False)():
            raise ValueError('linked package directory')
    for path in directory.iterdir():
        if path.is_symlink():
            raise ValueError('linked package input: ' + path.name)
        if path.is_file() and (path.suffix in ('.thy', '.json', '.tsv', '.ML') or path.name == 'ROOT'):
            result[path.name] = hashlib.sha256(path.read_bytes()).hexdigest()
    return result


def canonical_path(path):
    path = Path(path).resolve()
    for directory, (view, _) in _views.items():
        if path.is_relative_to(view):
            return str(Path(directory) / path.relative_to(view))
    return str(path)


def register(directory, factory):
    _factories[str(Path(directory).resolve())] = factory


def _definition_replay_args(source, ownership, extra_args):
    """Retain the published current-module name, including explicit overrides."""
    arguments = list(extra_args)
    if not ownership:
        return arguments
    source = Path(source).resolve()
    header_names = {row['theory'].rsplit('.', 1)[1]
                    for row in ownership['headers']
                    if row['kind'] == 'header_definition'
                    and Path(row['source']).resolve() == source}
    if header_names:
        names = header_names
    else:
        names = {Path(name).stem for name in ownership['generated_definitions']
                 if name not in ownership['owned_files']}
    if len(names) > 1:
        raise ValueError('ambiguous published current definition module')
    if not names:
        return arguments
    name = next(iter(names))
    supplied = []
    for index, argument in enumerate(arguments):
        if argument.startswith('--def-file-name='):
            supplied.append(argument.split('=', 1)[1])
        elif argument == '--def-file-name':
            if index + 1 == len(arguments):
                raise ValueError('missing replay definition module name')
            supplied.append(arguments[index + 1])
    if any(value != name for value in supplied):
        raise ValueError('replay definition module differs from published identity')
    if not supplied:
        arguments.append('--def-file-name=' + name)
    return arguments


def materialize(directory, *, source=None, includes=(), extra_args=(), binary_dir=None,
                explicit_types=False, no_strategy_gen=False):
    directory = Path(directory).absolute()
    snapshot(directory)
    directory = directory.resolve()
    from package_paths import HEADER_OWNERSHIP_RECEIPT, validate_header_owner_dependencies
    header_ownership = (validate_header_owner_dependencies(directory)
                        if (directory / HEADER_OWNERSHIP_RECEIPT).is_file() else None)
    if all((directory / name).is_file() for name in METADATA[:2]):
        return directory
    key = str(directory)
    before = snapshot(directory)
    # Source-only publications may omit the ownership receipt. Default program
    # theories still belong to the generator, not to the user support library.
    programs = (set(header_ownership['generated_definitions']) if header_ownership else
                {n for n in before if n.endswith(('_c_program.thy', '_h_program.thy'))})
    if key in _views:
        view, original = _views[key]
        if original != before:
            raise ValueError('source-only package changed during checking')
        return view
    # Replayed case libraries are preferred generation inputs. Their resolver
    # requires repository-local paths, even for byte-identical temporary copies.
    # Scope this location to replay; process containment still uses the OS temp
    # directory, whose private permissions are essential on WSL/Windows mounts.
    replay_base = ROOT / '.tmp' / 'isabelle-package-replay'
    for parent in (replay_base, *replay_base.parents):
        if parent.is_symlink() or getattr(parent, 'is_junction', lambda: False)():
            raise ValueError('linked package replay directory')
    replay_base.mkdir(parents=True, exist_ok=True)
    temporary = tempfile.TemporaryDirectory(prefix='qcp-package-replay-', dir=replay_base if directory.is_relative_to(ROOT.resolve()) else None)
    _temporary.append(temporary)
    replay = Path(temporary.name) / 'fresh'
    replay.mkdir()
    if key in _factories:
        _factories[key](replay)
    else:
        if source is None:
            from package_paths import strategy_task_record
            owner = strategy_task_record(ROOT, directory) if directory.is_relative_to(ROOT.resolve()) else None
            value = owner.get('source') if owner else None
            if value:
                if Path(value).is_absolute() or '..' in Path(value).parts or not value.startswith('QCP_examples/'):
                    raise ValueError('invalid strategy source identity')
                source = ROOT / value
        if source is None:
            raise ValueError('Source-only package requires --input-source; metadata is regenerated in a temporary directory')
        source = Path(source).resolve()
        goals = list(directory.glob('*_goal.thy'))
        if len(goals) != 1:
            raise ValueError('expected one source-only goal theory')
        header = goals[0].read_text(encoding='utf-8')
        profiles = set(re.findall(r'\bQCP(32|64)(BE|LE)(_String)?_Operations\b', header))
        sessions = re.findall(r'^session\s+(?:"([^"\n]+)"|([^\s=]+))\s*=', (directory / 'ROOT').read_text(encoding='utf-8'), re.M)
        if len(profiles) != 1 or len(sessions) != 1:
            raise ValueError('ambiguous source-only profile or session')
        bits, endian, string = next(iter(profiles))
        for path in directory.glob('*.thy'):
            if path.name in programs:
                continue
            if not path.stem.endswith(('_goal', '_goal_check', '_proof_auto', '_proof_manual', '_proof_lib', '_strategy_proof', '_h_program_spec_proof')):
                shutil.copy2(path, replay / path.name)
        command = [sys.executable, '-B', str(ROOT / 'scripts/generate-isabelle.py'),
                   '--input', str(source), '--output', str(replay),
                   '--session', next(name for name in sessions[0] if name),
                   '--arch', bits, '--endian', 'big' if endian == 'BE' else 'little']
        if source.suffix != '.strategies':
            command += ['--goal-name', goals[0].stem]
        for include in dict.fromkeys([source.parent, *includes]):
            command += ['--include', str(include)]
        for argument in _definition_replay_args(source, header_ownership, extra_args):
            command += ['--extra-arg=' + argument]
        if header_ownership:
            for dependency in header_ownership.get('dependencies', []):
                command += ['--header-owner-package', dependency['directory']]
        if binary_dir:
            command += ['--binary-dir', str(binary_dir)]
        if explicit_types:
            command += ['--explicit-types']
        if no_strategy_gen:
            command += ['--no-strategy-gen']
        from package_paths import source_dependencies
        def source_snapshot():
            paths = source_dependencies(source, [source.parent, *includes])
            return {str(path): hashlib.sha256(path.read_bytes()).hexdigest() for path in paths}
        inputs = source_snapshot()
        result = subprocess.run(command, cwd=ROOT, capture_output=True, text=True, encoding='utf-8', timeout=1800)
        if result.returncode:
            raise ValueError('metadata replay failed: ' + (result.stderr + result.stdout)[-6000:])
        if inputs != source_snapshot():
            raise ValueError('source inputs changed during metadata replay')
    files = dict(line.split('\t') for line in (replay / 'ISABELLE_FILES.tsv').read_text(encoding='utf-8').splitlines())
    if not programs <= files.keys():
        raise ValueError('current source no longer generates program: ' + ', '.join(sorted(programs - files.keys())))
    for name in files:
        if name.endswith(('_goal.thy', '_goal_check.thy', '_c_program.thy', '_h_program.thy')) or name == 'ROOT' or name in programs:
            if not (directory / name).is_file() or (directory / name).read_bytes() != (replay / name).read_bytes():
                raise ValueError('current source does not regenerate published file: ' + name)
    if header_ownership:
        replay_receipt = replay / HEADER_OWNERSHIP_RECEIPT
        if (not replay_receipt.is_file() or json.loads(replay_receipt.read_text(encoding='utf-8')) !=
                json.loads((directory / HEADER_OWNERSHIP_RECEIPT).read_text(encoding='utf-8'))):
            raise ValueError('current source does not regenerate published header ownership')
        validate_header_owner_dependencies(directory)
    view = Path(temporary.name) / 'checked'
    view.mkdir()
    for name in before:
        shutil.copy2(directory / name, view / name)
    for name in METADATA:
        shutil.copy2(replay / name, view / name)
    if before != snapshot(directory):
        raise ValueError('package changed during metadata replay')
    _views[key] = view, before
    return view


def verify_inputs():
    for directory, (_, expected) in _views.items():
        if snapshot(Path(directory)) != expected:
            raise ValueError('published package changed during checking')
