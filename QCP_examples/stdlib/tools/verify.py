#!/usr/bin/env python3
"""Regenerate libc VCs in .tmp, compare generated modules, and build their Rocq interfaces."""
from pathlib import Path
import argparse
import hashlib
import json
import platform
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / 'scripts'))
from generation_tasks import STDLIB_CASES as CASES, configured_args, logic_path, output_directory

def default_symexec():
    if sys.platform == 'darwin':
        directory = 'macos-arm64' if platform.machine() == 'arm64' else 'macos-x86_64'
    elif sys.platform == 'win32':
        directory = 'windows'
    else:
        directory = 'linux'
    return ROOT / 'bin' / directory / ('symexec.exe' if sys.platform == 'win32' else 'symexec')

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--symexec', type=Path, default=default_symexec())
    ap.add_argument('--make', default=shutil.which('mingw32-make') or 'make')
    ap.add_argument('--dune', help='explicitly use the legacy dune build instead of Make')
    ap.add_argument('--glibc-source', type=Path, help='glibc 2.40 source tree for optional source correspondence checks')
    ap.add_argument('--case', action='append', choices=[f'{c[0]}/{c[2]}' for c in CASES],
                    help='select a translation unit; repeat to select several')
    ap.add_argument('--generate-only', action='store_true')
    ap.add_argument('--build-only', action='store_true')
    args = ap.parse_args()
    if args.generate_only and args.build_only:
        ap.error('choose at most one of --generate-only / --build-only')
    out = ROOT / '.tmp/stdlib-verification'
    out.mkdir(parents=True, exist_ok=True)
    records = []
    selected = [c for c in CASES if not args.case or f'{c[0]}/{c[2]}' in args.case]
    if not args.build_only:
        if args.glibc_source:
            for name in ('check_memmove_core_source.py', 'check_strstr_source.py'):
                subprocess.run([sys.executable, str(Path(__file__).with_name(name)),
                    '--glibc-source', str(args.glibc_source.resolve())], cwd=ROOT, check=True)
        else:
            print('Source correspondence checks skipped: supply --glibc-source for glibc 2.40.', flush=True)
        for family, source, stem, _, _ in selected:
            parent = out / family
            parent.mkdir(parents=True, exist_ok=True)
            dest = Path(tempfile.mkdtemp(prefix=stem + '-', dir=parent))
            directory = Path('QCP_examples/stdlib') / family
            srcdir = ROOT / directory
            formal = ROOT / output_directory(directory)
            namespace = logic_path(directory)
            # Strategy outputs are isolated too: a copied input prevents any generator
            # path derived from the source filename from touching checked-in files.
            inputs = dest / 'inputs'
            inputs.mkdir(exist_ok=True)
            for p in srcdir.iterdir():
                if p.is_file() and p.suffix in ('.c', '.h', '.strategies'):
                    shutil.copy2(p, inputs / p.name)
            command = [str(args.symexec.resolve()), '--input-file', str(inputs / source),
                '-I' + str(ROOT / 'QCP_examples/verification') + '/', '-I' + str(inputs) + '/',
                '--coq-output-dir', dest.as_posix() + '/',
                '--proof-manual-as-template', '--coq-logic-path', namespace,
                '-slp', str(inputs), namespace, '--no-exec-info',
                *configured_args(directory / source)]
            with (dest / 'symexec.log').open('w') as log:
                result = subprocess.run(command, cwd=dest, stdout=log, stderr=subprocess.STDOUT)
            # A renamed or missing Program must not pass merely because the goal
            # text happens to match. Manual templates (.v.in) are never compared.
            required = {stem + suffix for suffix in (
                '_goal.v', '_goal_check.v', '_proof_auto.v',
                '_c_program.v', '_c_program_spec.v')}
            actual = {p.name for p in dest.glob('*.v')}
            mismatches = sorted((required - actual) | {
                name for name in actual if not (formal / name).is_file()
                or (dest / name).read_bytes() != (formal / name).read_bytes()})
            matches = stem + '_goal.v' not in mismatches
            records.append({'case': family + '/' + stem, 'returncode': result.returncode,
                'goal_matches_formal': matches, 'mismatches': mismatches,
                'directory': str(dest),
                'source_sha256': hashlib.sha256((srcdir / source).read_bytes()).hexdigest()})
            (dest / 'result.json').write_text(json.dumps(records[-1], indent=2) + '\n')
            (out / 'generation.json').write_text(json.dumps(records, indent=2) + '\n')
            print(f'{family}/{stem}: exit={result.returncode}, mismatches={mismatches}', flush=True)
            if result.returncode or mismatches:
                print(f'Inspect {dest}', file=sys.stderr)
                return 1
    if not args.generate_only:
        targets = [f'Rocq/examples/stdlib/{family}/{stem}_goal_check.vo'
                   for family, _, stem, _, _ in selected]
        targets += ['Rocq/examples/stdlib/glibc/' + name + '.vo' for name in
                    ('check_memmove_core', 'check_strstr_composed', 'check_strlen_word')]
        if args.dune:
            command = [args.dune, 'build', '--root', str(ROOT), '--cache=disabled',
                       '--display=short', *targets]
        else:
            command = [args.make, '-C', 'Rocq', '-k', '-j4',
                       *(target.removeprefix('Rocq/') for target in targets)]
        log_path = out / ('dune.log' if args.dune else 'make.log')
        with log_path.open('w') as log:
            result = subprocess.run(command, cwd=ROOT, stdout=log, stderr=subprocess.STDOUT)
        (out / 'build.json').write_text(json.dumps({'returncode': result.returncode,
            'targets': targets}, indent=2) + '\n')
        print(f'Rocq build: exit={result.returncode}; log: {log_path}', flush=True)
        if result.returncode:
            return result.returncode
    return 0

if __name__ == '__main__':
    raise SystemExit(main())
