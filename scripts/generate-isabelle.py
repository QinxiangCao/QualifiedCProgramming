"""Generate an Isabelle program or independent strategy package."""
from __future__ import annotations

import argparse
import hashlib
import json
import shutil
from pathlib import Path
import platform
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
TOOLS = ROOT / "Isabelle/CPredInterface/tools"


def binary_directory() -> Path:
    machine = platform.machine().lower()
    if machine not in {"amd64", "x86_64"}:
        raise ValueError("No bundled Isabelle printer for this architecture; use --binary-dir")
    if sys.platform == "win32":
        return ROOT / "bin/windows"
    if sys.platform.startswith("linux"):
        return ROOT / "bin/linux"
    raise ValueError("Bundled Isabelle printers support Windows/Linux; use --binary-dir for another build")


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--case", help="registered case from Isabelle/CPredInterface/config/cases.json")
    source.add_argument("--input", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--session")
    parser.add_argument("--kind", choices=["program", "strategy"])
    parser.add_argument("--goal-name")
    parser.add_argument("--arch", choices=["32", "64"], default="32")
    parser.add_argument("--endian", choices=["big", "little"], default="big")
    parser.add_argument("--include", type=Path, action="append", default=[])
    parser.add_argument("--header-owner-package", type=Path, action="append", default=[],
                        help="canonical header/strategy package owner (repeatable)")
    parser.add_argument("--extra-arg", action="append", default=[])
    parser.add_argument("--binary-dir", type=Path)
    parser.add_argument("--backup-overwrite", action="store_true")
    parser.add_argument("--explicit-types", action="store_true", help="emit fully annotated reference formulas")
    parser.add_argument("--no-strategy-gen", action="store_true", help="omit external strategy correctness generation and interfaces, as in Rocq")
    args = parser.parse_args(argv)
    try:
        cases = json.loads((ROOT / "Isabelle/CPredInterface/config/cases.json").read_text(encoding="utf-8"))
        selected = {}
        if args.case:
            if args.case not in cases:
                raise ValueError("Unknown case: " + args.case + "; available: " + ", ".join(sorted(cases)))
            selected = cases[args.case]
            if selected.get("status") == "source-annotations-pending":
                raise ValueError("Case requires source-annotation adaptation: " + args.case)
        input_file = (ROOT / selected["input"] if selected else args.input.expanduser()).resolve()
        if not input_file.is_file():
            raise ValueError("Input does not exist: " + str(input_file))
        kind = args.kind or ("strategy" if input_file.suffix == ".strategies" else "program")
        if kind == "strategy" and input_file.suffix != ".strategies":
            raise ValueError("Strategy input must be a .strategies file")
        session = args.session or selected.get("session")
        if not session:
            raise ValueError("Custom input requires --session")
        goal = args.goal_name or selected.get("goal_name")
        if kind == "strategy" and goal:
            raise ValueError("--goal-name is only supported for program packages")
        includes = [ROOT / value for value in selected.get("include", [])] + [p.expanduser().resolve() for p in args.include]
        for directory in includes:
            if not directory.is_dir():
                raise ValueError("Include directory does not exist: " + str(directory))
        binaries = args.binary_dir.expanduser().resolve() if args.binary_dir else binary_directory()
        executable = binaries / (("StrategyCheck" if kind == "strategy" else "symexec") + (".exe" if sys.platform == "win32" else ""))
        if not executable.is_file():
            raise ValueError("Missing printer executable: " + str(executable))
        help_result = subprocess.run([str(executable), "--help"], capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=15)
        help_text = help_result.stdout + help_result.stderr
        if help_result.returncode or not all(flag in help_text for flag in ("--isabelle-output-dir", "--isabelle-session")):
            raise ValueError("Executable does not provide the Isabelle printer interface: " + str(executable))
        if "--isabelle-config" in help_text:
            raise ValueError("Executable uses the retired TSV interface; rebuild the source-annotation printer")
        command = [sys.executable, "-B", str(TOOLS / "generate_package.py"), "--kind", kind, "--input", str(input_file), "--output", str(args.output.expanduser().resolve()),
                   "--session", session, "--arch", args.arch, "--endian", args.endian]
        if goal:
            command += ["--goal-name", goal]
        if kind == "program":
            command += ["--extra-arg=--no-exec-info"]
        for directory in includes:
            command += ["--include", str(directory)]
        for directory in args.header_owner_package:
            command += ["--header-owner-package", str(directory.expanduser().resolve())]
        for value in args.extra_arg:
            command += ["--extra-arg=" + value]
        if args.explicit_types:
            command += ["--extra-arg=--isabelle-explicit-types"]
        if args.no_strategy_gen:
            command += ["--no-strategy-gen"]
        if args.backup_overwrite:
            command += ["--backup-overwrite"]
        supports=[]
        sys.path.insert(0, str(TOOLS))
        from package_paths import source_dependencies, annotated_library_files
        source_inputs = source_dependencies(input_file, includes)
        preferred = [args.output.expanduser().resolve(),
                     *((ROOT/name).parent for name in selected.get('support_files', []))]
        shared = (set(annotated_library_files(ROOT, source_inputs, preferred=preferred)) -
                  set(annotated_library_files(ROOT, source_inputs, preferred=preferred, local_only=True,
                                             local_session=session)))
        receipt_path=args.output.expanduser().resolve()/"SUPPORT_INPUTS.json"
        previous=json.loads(receipt_path.read_text(encoding='utf-8')) if receipt_path.is_file() else []
        for name in selected.get("support_files", []):
            source=(ROOT/name).resolve()
            if source in shared:
                continue
            if not source.is_relative_to(ROOT) or not source.is_file():
                raise ValueError("Missing or invalid support source: "+name)
            destination=args.output.expanduser().resolve()/source.name
            digest=hashlib.sha256(source.read_bytes()).hexdigest()
            if destination.exists() and hashlib.sha256(destination.read_bytes()).hexdigest()!=digest:
                existing=hashlib.sha256(destination.read_bytes()).hexdigest()
                old=next((r for r in previous if r['copy']==source.name and r['source']==source.relative_to(ROOT).as_posix()),None)
                if old is None or old['sha256']!=existing:
                    raise ValueError("Support copy differs from current source and is preserved; review changes: "+str(destination))
            supports.append((source,destination,digest))
        for source,destination,digest in supports:
            destination.parent.mkdir(parents=True,exist_ok=True)
            if not destination.exists() or hashlib.sha256(destination.read_bytes()).hexdigest()!=digest:
                if destination.exists():
                    print("Updating unedited support copy; previous checks require rerun: "+str(destination),flush=True)
                shutil.copy2(source,destination)
        command += ["--strategycheck-command" if kind == "strategy" else "--symexec-command", str(executable)]
        result=subprocess.run(command, cwd=ROOT).returncode
        if result==0:
            tool_record=dict(native_sha256=hashlib.sha256(executable.read_bytes()).hexdigest(),native_path=str(executable),
                entrypoint_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                input_sha256=hashlib.sha256(input_file.read_bytes()).hexdigest())
            (args.output.expanduser().resolve()/"GENERATION_TOOL.json").write_text(json.dumps(tool_record,indent=2)+'\n',encoding='utf-8')
        if result==0 and supports:
            receipt=[dict(source=s.relative_to(ROOT).as_posix(),copy=d.name,sha256=h) for s,d,h in supports]
            (args.output.expanduser().resolve()/"SUPPORT_INPUTS.json").write_text(json.dumps(receipt,indent=2)+'\n',encoding='utf-8')
        return result
    except (OSError, ValueError, subprocess.TimeoutExpired) as error:
        parser.error(str(error))


if __name__ == "__main__":
    raise SystemExit(main())
