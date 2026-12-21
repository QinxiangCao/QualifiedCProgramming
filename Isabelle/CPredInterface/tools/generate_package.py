"""Generate a program or independent strategy package with the native backend."""
from pathlib import Path
import argparse
import re
import subprocess
from check_generated import inspect
from package_paths import finalize_generated_imports, collect_header_owners, finish_header_ownership

def main(argv=None):
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--input',type=Path,required=True)
    p.add_argument('--kind',choices=['program','strategy'],default='program')
    p.add_argument('--output',type=Path,required=True)
    p.add_argument('--session',required=True)
    p.add_argument('--goal-name',help='unique theory leaf name ending in _goal')
    p.add_argument('--arch',choices=['32','64'],default='32')
    p.add_argument('--endian',choices=['big','little'],default='big')
    p.add_argument('--include',type=Path,action='append',default=[])
    p.add_argument('--header-owner-package',type=Path,action='append',default=[],
                   help='package containing the canonical generated header theory (repeatable)')
    p.add_argument('--extra-arg',action='append',default=[])
    p.add_argument('--backup-overwrite',action='store_true')
    p.add_argument('--explicit-types',action='store_true',help='fully annotated reference output')
    p.add_argument('--no-strategy-gen',action='store_true',help='omit external strategy correctness interfaces, as in Rocq')
    commands=p.add_mutually_exclusive_group(required=True)
    commands.add_argument('--symexec-command',nargs=argparse.REMAINDER,help='native executable or command prefix; put last')
    commands.add_argument('--strategycheck-command',nargs=argparse.REMAINDER,help='native executable or command prefix; put last')
    args=p.parse_args(argv)
    if not args.input.is_file():p.error('input does not exist')
    strategy=args.kind=='strategy'
    if strategy and args.input.suffix!='.strategies':p.error('input must be an existing .strategies file')
    if strategy and args.goal_name:p.error('--goal-name is only supported for program packages')
    executable=args.strategycheck_command if strategy else args.symexec_command
    if not executable:p.error('native command does not match package kind')
    goal=args.goal_name or args.input.stem+'_goal'
    if not strategy and not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*_goal',goal):p.error('goal name must be an Isabelle identifier ending in _goal')
    stem=goal[:-5];out=args.output.resolve()
    if any(value.startswith('--isabelle-header-owner') for value in args.extra_arg):
        p.error('use --header-owner-package so ownership sources and theory hashes are checked')
    try:
        header_owners = collect_header_owners(args.input, args.include, args.header_owner_package,
            arch=args.arch, endian=args.endian, output=out)
    except (OSError, ValueError, KeyError, TypeError) as error:
        p.error(str(error))
    cmd=executable+['--input-file='+str(args.input.resolve()),
        '--isabelle-output-dir='+str(out),'--isabelle-session='+args.session,
        '--arch='+args.arch,'--endian='+args.endian]
    cmd += ['--isabelle-header-owner=' + source + '=' + owner['theory'] + '@' + owner['fingerprint']
            for source, owner in sorted(header_owners.items())]
    if not strategy:cmd += [
        '--goal-file='+str(out/(goal+'.thy')),
        '--proof-auto-file='+str(out/(stem+'_proof_auto.thy')),
        '--proof-manual-file='+str(out/(stem+'_proof_manual.thy'))]
    if strategy:
        for directory in args.include:cmd+=['-I'+str(directory.resolve())]
        cmd+=args.extra_arg
    if args.backup_overwrite:cmd+=['--gen-and-backup']
    if args.explicit_types:cmd+=['--isabelle-explicit-types']
    if args.no_strategy_gen:cmd+=['--no-strategy-gen']
    if not strategy:
        for directory in args.include:cmd+=['-I'+str(directory.resolve())]
        cmd+=args.extra_arg
    result=subprocess.run(cmd)
    if result.returncode:return result.returncode
    if strategy and '--no-strategy-gen' in cmd:
        print('Strategy correctness generation disabled; no package was generated or checked')
        return 0
    finalize_generated_imports(out)
    try:
        finish_header_ownership(out, header_owners)
    except (OSError, ValueError, KeyError, TypeError) as error:
        p.error(str(error))
    _,_,_,entries,_,profile=inspect(out)
    if strategy:
        print(f'{profile}: {len(entries)} strategy conditions; proofs pending')
    else:
        print(f'{profile}: {len(entries)} goals, {sum(r.startswith("primary-") for _,r in entries)} primary obligations; proofs pending')
    return 0

if __name__=='__main__':raise SystemExit(main())
