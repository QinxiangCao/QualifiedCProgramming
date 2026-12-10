"""Strict, content-bound strategy parent heaps for isolated package checks."""
from contextlib import contextmanager, ExitStack
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time
import uuid

BASE = 'SimpleC_Printer_Interface'
FORMAT = 1


def digest(path):
    sha = hashlib.sha256()
    with Path(path).open('rb') as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b''):
            sha.update(block)
    return sha.hexdigest()


def native_path(value):
    match = re.fullmatch(r'/cygdrive/([A-Za-z])/(.*)', value)
    return Path(match[1] + ':/' + match[2]) if os.name == 'nt' and match else Path(value)


def atomic_text(path, value):
    temporary = path.with_name(path.name + '.' + uuid.uuid4().hex + '.tmp')
    with temporary.open('w', encoding='utf-8', newline='\n') as stream:
        stream.write(value); stream.flush(); os.fsync(stream.fileno())
    os.replace(temporary, path)


@contextmanager
def construction_lock(root, timeout):
    root.mkdir(parents=True, exist_ok=True)
    for part in (root, *root.parents):
        if part.is_symlink():
            raise ValueError('strategy cache cannot use linked directories')
    with (root / 'construction.lock').open('a+b') as stream:
        if stream.seek(0, 2) == 0:
            stream.write(b'\0'); stream.flush()
        started = time.monotonic()
        while True:
            try:
                stream.seek(0)
                if os.name == 'nt':
                    import msvcrt
                    msvcrt.locking(stream.fileno(), msvcrt.LK_NBLCK, 1)
                else:
                    import fcntl
                    fcntl.flock(stream, fcntl.LOCK_EX | fcntl.LOCK_NB)
                break
            except (OSError, BlockingIOError):
                if time.monotonic() - started >= timeout:
                    raise ValueError('strategy cache construction lock timed out')
                time.sleep(0.1)
        try:
            yield
        finally:
            stream.seek(0)
            if os.name == 'nt':
                import msvcrt
                msvcrt.locking(stream.fileno(), msvcrt.LK_UNLCK, 1)
            else:
                import fcntl
                fcntl.flock(stream, fcntl.LOCK_UN)


def source_snapshot(isa, directories, strategy_inputs):
    """Conservative project closure; Isabelle also validates its build database."""
    files = {Path(path): value for path, value in strategy_inputs.items()}
    inventory = isa / 'integration/PRODUCTION_THEORIES.json'
    for row in json.loads(inventory.read_text(encoding='utf-8'))['theories']:
        path = isa / row['path']; files[path] = digest(path)
    for path in (inventory, isa / 'ROOTS', isa / 'afp.lock.json', Path(__file__),
                 Path(__file__).with_name('check_generated.py'), Path(__file__).with_name('private_build.py')):
        files[path] = digest(path)
    for directory in isa.iterdir():
        if directory.is_dir() and not directory.name.startswith('.') and directory.name not in {
                'examples', 'context_closeout', 'declaration_audit', 'docs', 'maintenance'}:
            for path in [*directory.rglob('*.ML'), *directory.rglob('ROOT')]:
                if 'maintenance' in path.relative_to(isa).parts: continue
                files[path] = digest(path)
    for directory in map(Path, directories):
        directory = directory.resolve()
        if directory == isa.resolve():
            continue
        # Extra roots can supply user libraries outside the production inventory.
        for path in directory.rglob('*'):
            if path.is_file() and (path.suffix in ('.thy', '.ML') or path.name == 'ROOT'):
                files[path] = digest(path)
    for path, expected in list(files.items()):
        if not path.is_file() or path.is_symlink() or digest(path) != expected:
            raise ValueError('strategy heap input changed: ' + str(path))
    for path, expected in strategy_inputs.items():
        if files[Path(path)] != expected:
            raise ValueError('strategy input changed after validation: ' + path)
    return {str(path.resolve()): value for path, value in sorted(files.items())}


def cache_key(inputs, environment, command, profile):
    from package_replay import canonical_path
    inputs = {canonical_path(path): value for path, value in inputs.items()}
    payload = dict(format=FORMAT, inputs=inputs, environment=environment, command=command, profile=profile)
    return hashlib.sha256(json.dumps(payload, sort_keys=True).encode()).hexdigest()


def stable_package_sources(directory, packages):
    """Keep Isabelle source locations stable across temporary metadata replays."""
    replacements = {}
    for index, package in enumerate(packages):
        target = directory / ('source_' + str(index))
        target.mkdir(exist_ok=True)
        if target.is_symlink() or getattr(target, 'is_junction', lambda: False)():
            raise ValueError('linked strategy cache source directory')
        files = {path.name: path.read_bytes() for path in package.iterdir()
                 if path.is_file() and (path.suffix in ('.thy', '.ML', '.tsv')
                                       or path.name in ('ROOT', 'SUPPORT_INPUTS.json'))}
        if set(path.name for path in target.iterdir()) - files.keys():
            raise ValueError('unexpected strategy cache source input')
        for name, data in files.items():
            destination = target / name
            if destination.exists():
                if destination.is_symlink() or not destination.is_file() or destination.read_bytes() != data:
                    raise ValueError('strategy cache source differs: ' + name)
            else:
                temporary = destination.with_name(name + '.' + uuid.uuid4().hex + '.tmp')
                with temporary.open('wb') as stream:
                    stream.write(data); stream.flush(); os.fsync(stream.fileno())
                os.replace(temporary, destination)
        replacements[package.resolve()] = target
    return replacements


def stable_source_packages(packages, directories):
    """Include replayed ancestor sessions, not only selected strategy packages."""
    from package_replay import canonical_path
    selected = {Path(path).resolve() for path in packages}
    for path in map(Path, directories):
        path = path.resolve()
        if canonical_path(path) != str(path) and (path / 'ROOT').is_file():
            selected.add(path)
    return sorted(selected, key=canonical_path)


def existing_entry(directory, key, expected_files, heap_directory):
    receipt_path = directory / 'receipt.json'
    try:
        receipt = json.loads(receipt_path.read_text(encoding='utf-8'))
        if receipt['key'] != key or not re.fullmatch(r'build_[0-9a-f]{12}', receipt['directory']):
            return None
        location = directory / receipt['directory']
        session = 'QCP_Strategy_Heap_' + key[:24] + '_' + receipt['directory'][6:]
        if receipt['session'] != session or location.is_symlink():
            return None
        expected = expected_files(session)
        if any(not (location / name).is_file() or (location / name).is_symlink() or
               (location / name).read_text(encoding='utf-8') != text for name, text in expected.items()):
            return None
        heap = heap_directory / session
        if not heap.is_file() or heap.is_symlink() or digest(heap) != receipt['heap_sha256']:
            return None
        return receipt
    except (OSError, ValueError, KeyError, TypeError):
        return None


def audit_source_imports(session, sources, directories, api):
    """Audit shared copies under their explicitly declared ancestor identity."""
    aliases, inputs = api.shared_source_imports(sources, directories)
    imports = {source.stem: aliases.get(source.stem, session + '.' + source.stem)
               for source in sources}
    return imports, inputs


def prepare(args, strategy_inputs, api):
    from package_replay import canonical_path
    isa = api.ISA
    cache_root = isa / '.cache/strategy_heaps'
    started = time.monotonic()
    packages = sorted({Path(path).parent for path in strategy_inputs
                       if Path(path).name.endswith('_strategy_goal.thy')}, key=canonical_path)
    if not packages:
        raise ValueError('strategy parent heap requested without registered strategy goals')
    with construction_lock(cache_root, args.timeout), ExitStack() as reads:
        keys = ['ISABELLE_IDENTIFIER', 'ML_IDENTIFIER', 'ISABELLE_HEAPS', 'ISABELLE_HOME']
        expression = ('println("QCP_STRATEGY_HEAP_ENV=" + isabelle.JSON.Format(List('
            'isabelle.Isabelle_System.getenv("ISABELLE_IDENTIFIER"), isabelle.ML_Settings.init().ml_identifier, '
            'isabelle.Isabelle_System.getenv("ISABELLE_HEAPS"), isabelle.Isabelle_System.getenv("ISABELLE_HOME"))))')
        probe = subprocess.run(args.isabelle_command + ['scala', '-e', expression],
                               capture_output=True, encoding='utf-8')
        records = [line.partition('=')[2] for line in probe.stdout.splitlines() if line.startswith('QCP_STRATEGY_HEAP_ENV=')]
        values = json.loads(records[0]) if len(records) == 1 else []
        if probe.returncode or len(values) != len(keys) or not all(isinstance(value, str) and value for value in values):
            raise ValueError('cannot determine Isabelle heap identity: ' + (probe.stderr + probe.stdout)[-1500:])
        environment = dict(zip(keys, values))
        heap_directory = native_path(environment['ISABELLE_HEAPS']) / environment['ML_IDENTIFIER']
        # Hashes and cache validation also read shared heaps. Release their
        # permit before requesting any shared build, then validate again.
        import private_build
        from isabelle_backend.build_resources import read_access
        identity = dict(user=os.path.normcase(str(heap_directory.parent.resolve())),
                        ml=environment['ML_IDENTIFIER'])
        def begin_read():
            reads.enter_context(read_access(identity, output=cache_root,
                timeout=float(os.environ.get('QCP_ISABELLE_QUEUE_TIMEOUT_SECONDS', '1800'))))
        begin_read()
        build = args.isabelle_command + ['build', '-b', '-v', '-o', 'quick_and_dirty=false',
            '-o', 'threads=1', '-o', 'parallel_proofs=0', '-o', 'timeout=' + str(args.timeout),
            '-d', api.isabelle_path(isa), '-d', api.isabelle_path(isa / 'CPredInterface')]
        for directory in dict.fromkeys(args.directory):
            build += ['-d', api.isabelle_path(directory)]
        parent = heap_directory / BASE
        base_seconds = 0.0
        def build_base():
            from private_build import run_build
            begin = time.monotonic()
            with __import__('tempfile').TemporaryDirectory(prefix='qcp-parent-preparation-') as output:
                result = run_build(build + [BASE], output=output,
                    timeout=float(os.environ.get('QCP_ISABELLE_EXEC_TIMEOUT_SECONDS', '1800')), shared=True)
            if result.returncode:
                raise ValueError('strict production parent build failed')
            return time.monotonic() - begin
        if not parent.is_file():
            reads.close()
            base_seconds = build_base()
            begin_read()
        inputs = source_snapshot(isa, args.directory, strategy_inputs)
        if not parent.is_file():
            raise ValueError('strict production parent heap missing')
        inputs[str(parent.resolve())] = digest(parent)
        audits, sessions = {}, []
        caller_rows = [row.split('\t') for row in (Path(args.generated) / 'ISABELLE_GOALS.tsv').read_text(encoding='utf-8').splitlines()]
        source_overrides = dict(value.split('=', 1) for value in args.strategy_source)
        for index, package in enumerate(packages):
            _, _, names, entries, files, profile = api.inspect(package)
            rows = [row.split('\t') for row in (package / 'ISABELLE_GOALS.tsv').read_text(encoding='utf-8').splitlines()]
            metadata = {row[0]: row[1] for row in rows if len(row) == 2}
            identities = [row[1] for row in caller_rows if row[0] == 'strategy_source' and row[2] == metadata.get('input')]
            if len(identities) != 1:
                raise ValueError('strategy cache source identity is missing or ambiguous')
            api.validate_sources(package, entries, files, 'strict', source_overrides.get(identities[0]))
            sessions.extend(names)
            sources = list(package.glob('*.thy'))
            for name in ('ISABELLE_GOALS.tsv', 'ISABELLE_FILES.tsv', 'SUPPORT_INPUTS.json', 'ROOT'):
                if (package / name).is_file():
                    inputs[str((package / name).resolve())] = digest(package / name)
            goal = next(Path(name).stem for name in files if name.endswith('_strategy_goal.thy'))
            check = next(Path(name).stem for name in files if name.endswith('_strategy_goal_check.thy'))
            imports, shared_inputs = audit_source_imports(names[0], sources, args.directory, api)
            for path, expected in shared_inputs.items():
                if path in inputs and inputs[path] != expected:
                    raise ValueError('shared theory ancestor changed after validation: ' + path)
                inputs[path] = expected
            leaf = 'Strategy_Heap_Audit_' + str(index)
            text = api.audit_text(check, goal, entries, files, profile, True, sources, rows, source_imports=imports)
            audits[leaf + '.thy'] = text.replace('theory Printer_VC_Audit imports', 'theory ' + leaf + ' imports', 1)
        key = cache_key(inputs, environment, args.isabelle_command, api.inspect(args.generated)[-1])
        directory = cache_root / key
        directory.mkdir(exist_ok=True)
        original_directories, original_build = list(args.directory), list(build)
        source_packages = stable_source_packages(packages, original_directories)
        def stable_build_sources():
            replacements = stable_package_sources(directory, source_packages)
            args.directory = [str(replacements.get(Path(path).resolve(), Path(path))) for path in original_directories]
            build[:] = original_build
            # Both the parent build and its consumer must resolve the same sessions
            # from these stable locations, not from a fresh replay directory.
            for index, item in enumerate(build[:-1]):
                if item == '-d':
                    for original, replacement in replacements.items():
                        if build[index + 1] == api.isabelle_path(original):
                            build[index + 1] = api.isabelle_path(replacement)
            return {str(path): digest(path) for target in replacements.values() for path in target.iterdir()}
        stable_inputs = stable_build_sources()
        def expected_files(session):
            root = (f'session {session} = {BASE} +\n'
                    ' options [quick_and_dirty=false, threads=1, parallel_proofs=0]\n'
                    ' sessions ' + ' '.join(sorted(set(sessions))) + '\n'
                    ' theories ' + ' '.join(Path(name).stem for name in audits) + '\n')
            return {**audits, 'ROOT': root}
        def completed(receipt, status, build_seconds=0.0):
            location = directory / receipt['directory']
            heap = heap_directory / receipt['session']
            checked_inputs = {**inputs, **stable_inputs, str(heap): receipt['heap_sha256'],
                **{str(location / name): digest(location / name) for name in expected_files(receipt['session'])}}
            return dict(parent=receipt['session'], directory=str(location), key=key, status=status,
                base_build_seconds=base_seconds, cache_build_seconds=build_seconds,
                total_seconds=time.monotonic() - started,
                heap_sha256=receipt['heap_sha256'], inputs=inputs, checked_inputs=checked_inputs,
                receipt=str(directory / 'receipt.json'), command=receipt['command'],
                parent_build_validation='normal isolated check build validates the parent graph')
        old = existing_entry(directory, key, expected_files, heap_directory)
        if old:
            return completed(old, 'validated-existing-entry')
        if base_seconds == 0.0:
            reads.close()
            base_seconds = build_base()
            begin_read()
            if any(not Path(path).is_file() or digest(path) != value for path, value in inputs.items()
                   if path != str(parent.resolve())):
                raise ValueError('strategy inputs changed while preparing the production parent')
            inputs[str(parent.resolve())] = digest(parent)
            key = cache_key(inputs, environment, args.isabelle_command, api.inspect(args.generated)[-1])
            directory = cache_root / key
            directory.mkdir(exist_ok=True)
            stable_inputs = stable_build_sources()
            old = existing_entry(directory, key, expected_files, heap_directory)
            if old:
                return completed(old, 'validated-existing-entry')
        variant = 'build_' + uuid.uuid4().hex[:12]
        session = 'QCP_Strategy_Heap_' + key[:24] + '_' + variant[6:]
        location = directory / variant
        location.mkdir()
        for name, text in expected_files(session).items():
            atomic_text(location / name, text)
        build_started = time.monotonic()
        command = build + ['-d', api.isabelle_path(location), session]
        reads.close()
        from private_build import run_build
        if run_build(command, output=location / 'build-output',
            timeout=float(os.environ.get('QCP_ISABELLE_EXEC_TIMEOUT_SECONDS', '1800')), shared=True).returncode:
            raise ValueError('strict strategy parent audit/build failed')
        build_seconds = time.monotonic() - build_started
        begin_read()
        if any(not Path(path).is_file() or digest(path) != value for path, value in inputs.items()):
            raise ValueError('strategy parent inputs changed during build')
        heap = heap_directory / session
        if not heap.is_file():
            raise ValueError('strict strategy parent heap was not saved')
        receipt = dict(key=key, directory=variant, session=session, heap_sha256=digest(heap),
                       inputs=inputs, environment=environment, command=command)
        atomic_text(directory / 'receipt.json', json.dumps(receipt, sort_keys=True, indent=2) + '\n')
        return completed(receipt, 'built-strict-entry', build_seconds)
