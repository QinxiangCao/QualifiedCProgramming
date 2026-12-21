#!/usr/bin/env python3
"""Refresh Lean outputs, preserving existing proofs and reporting every input."""

import argparse
import concurrent.futures
from dataclasses import dataclass
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

from binaries import find_binary
import generation_tasks as rocq

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / "scripts/lean-generation-inputs.txt"
SCOPES = {
    "qcp-demos-llm": "QCP_examples/QCP_demos_LLM/",
    "qcp-demos-human": "QCP_examples/QCP_demos_human/",
    "qcp-demos-tutorial": "QCP_examples/QCP_demos_tutorial/",
    "llm-bench": "QCP_examples/LLM_bench/",
    "stdlib": "QCP_examples/stdlib/",
    "verification": "QCP_examples/verification/",
    "test-code-verify": "QCP_examples/test_code_verify/",
}

@dataclass(frozen=True)
class Input:
    tool: str
    source: str
    output: str
    stem: str

    @property
    def generated_stem(self):
        return self.stem + ("_strategy" if self.tool == "StrategyCheck" else "")


def read_manifest(path=MANIFEST):
    inputs = []
    destinations = set()
    for line in path.read_text(encoding="utf-8").splitlines():
        if not line or line.startswith("#"):
            continue
        item = Input(*line.split("|"))
        if item.tool not in {"symexec", "StrategyCheck"}:
            raise ValueError(f"Unknown tool: {item.tool}")
        target = (ROOT / "Lean/examples" / item.output).resolve()
        if not target.is_relative_to((ROOT / "Lean/examples").resolve()):
            raise ValueError(f"Output escapes Lean/examples: {item.output}")
        key = (item.output, item.generated_stem)
        if key in destinations:
            raise ValueError(f"Duplicate generation destination: {key}")
        destinations.add(key)
        inputs.append(item)
    return inputs


def excluded(source):
    path = Path(source)
    if path.parts[:1] != ("QCP_examples",):
        return False
    relative = path.relative_to("QCP_examples")
    return relative.parts[:1] == ("Applications_human",) or relative.as_posix() in rocq.EXCLUDED


def default_output(source):
    relative = Path(source).relative_to("QCP_examples")
    if relative.parts[:2] == ("verification", "builtin"):
        return (Path("SimpleC/Verification/BuiltIn") / relative.parent.relative_to("verification/builtin")).as_posix()
    if relative.parts[0] == "stdlib":
        return (Path("SimpleC/stdlib") / relative.parent.relative_to("stdlib")).as_posix()
    if relative.parts[0] == "verification":
        return (Path("SimpleC/Verification") / relative.parent.relative_to("verification")).as_posix()
    return (Path("SimpleC/EE") / relative.parent).as_posix()


def sync_manifest():
    # Keep established aliases (e.g. lcs_n) and strategy bridge destinations.
    previous = {item.source: item for item in read_manifest()}
    inputs = {}
    sources = [(task.source, "symexec" if isinstance(task, rocq.ProgramVC) else "StrategyCheck")
               for task in rocq.discover_vcs(ROOT)]
    # Rocq refreshes these through BuiltinExport rather than discover_strategies.
    # Lean consumes the same exported strategy snapshots.
    sources += [(path.relative_to(ROOT), "StrategyCheck")
                for path in sorted((ROOT / rocq.BUILTIN_SOURCES).glob("*.strategies"))
                if rocq.is_builtin_snapshot(path)]
    for path, tool in sources:
        source = path.as_posix()
        if excluded(source):
            continue
        item = previous.get(source, Input(tool, source, default_output(source), path.stem))
        if item.output == "SimpleC/Verification/builtin":
            item = Input(tool, source, default_output(source), item.stem)
        inputs[source] = item
    # The generic shape strategy has a Lean-only source, separate from the
    # per-element builtin snapshots exported for both backends.
    for path in sorted((ROOT / "Lean/strategy-inputs").glob("*.strategies")):
        source = path.relative_to(ROOT).as_posix()
        inputs[source] = previous.get(source, Input(
            "StrategyCheck", source, "SimpleC/EE/QCP_demos_LLM/generated", path.stem))
    lines = [
        "# Rocq generation inputs, excluding Applications_human.",
        "# Shared exclusions: generation_tasks.EXCLUDED; builtin snapshots follow Rocq's export.",
        "# Existing aliases and the Lean strategy bridge are preserved.",
        "# Refresh inventory: python scripts/generate_lean.py --sync-manifest --list",
        "# tool|C/strategy input|Lean output directory (under Lean/examples)|module stem",
    ]
    lines += ["|".join((i.tool, i.source, i.output, i.stem))
              for i in sorted(inputs.values(), key=lambda x: (x.tool != "symexec", x.source))]
    MANIFEST.write_text("\n".join(lines) + "\n", encoding="utf-8")
    return read_manifest()


def command(item, output):
    source = Path(item.source)
    if source.parts[0] == "QCP_examples":
        search = rocq.search_args(source)
        search = [value.replace("SimpleC.StdLib", "SimpleC.stdlib") for value in search]
    else:
        search = ["-I" + source.parent.as_posix() + "/", "-slp",
                  source.parent.as_posix() + "/", item.output.replace("/", ".")]
        search += rocq.search_args(Path("QCP_examples/QCP_demos_LLM/bridge.c"))
    args = [str(find_binary(item.tool)), *search, "--input-file=" + item.source,
            "--no-exec-info", "--no-coq-gen", "--lean-output-dir=" + str(output),
            "--lean-logic-path=" + item.output.replace("/", ".")]
    if item.tool == "symexec" and item.stem != source.stem:
        args.append("--input-file-name=" + item.stem + source.suffix)
    if source.parts[0] == "QCP_examples":
        relative = source.relative_to("QCP_examples")
        args += rocq.EXTRA_ARGS.get(relative.as_posix(), [])
        owner = rocq.STRATEGY_PROGRAM_OWNERS.get(relative.as_posix())
        if owner:
            # A strategy may be under generated/ while the C program is not.
            module = ".".join(("SimpleC", "EE", *relative.parent.parts, owner))
            args.append("--def-file-name=" + module)
        # The ABI belongs to the input, unlike backend-specific module aliases.
        for flag in ("--arch", "--endian"):
            value = rocq.configured_value(rocq.SOURCES / relative, flag)
            if value is not None:
                args.extend([flag, value])
    return args


def is_auto_template(path):
    """Recognize the generator's exact sorry-only scaffold, not reviewed proofs."""
    return re.fullmatch(
        r"import ([\w.]+)\n\nset_option linter\.unusedVariables false\n\n"
        r"namespace ([\w.]+)\n\n"
        r"(?:open SimpleC\.SL\.CNotation SimpleC\.SL\.SeparationLogic SimpleC\.SL\.CommonAssertion\n\n"
        r"local instance : SacContext := \1\.\w+SacContext\n"
        r"local instance : SacArchContext := ⟨SimpleC\.SL\.CArch\.Arch(?:32|64)⟩\n"
        r"local instance : SacEndianContext := ⟨SimpleC\.SL\.CArch\.(?:Big|Little)Endian⟩\n\n)?"
        r"(?:theorem proof_of_[^\n]+ := by\n  sorry\n\n)*\n*end \2\n?",
        path.read_text(encoding="utf-8"),
    ) is not None


def publish_file(source, target):
    """Replace one generated file only after its complete contents are written."""
    data = source.read_bytes()
    if target.exists() and target.read_bytes() == data:
        return
    pending = None
    try:
        with tempfile.NamedTemporaryFile(dir=target.parent, prefix=target.name + ".",
                                         suffix=".tmp", delete=False) as stream:
            pending = Path(stream.name)
            stream.write(data)
        os.replace(pending, target)
    finally:
        if pending is not None:
            pending.unlink(missing_ok=True)


def publish(item, candidate):
    for suffix in ("_goal.lean", "_goal_check.lean"):
        if not (candidate / (item.generated_stem + suffix)).is_file():
            raise RuntimeError(f"Missing generated output: {item.generated_stem}{suffix}")
    destination = ROOT / "Lean/examples" / item.output
    destination.mkdir(parents=True, exist_ok=True)
    published, preserved = [], []
    for file in sorted(candidate.glob("*.lean")):
        target = destination / file.name
        generated = file.name.endswith(("_goal.lean", "_goal_check.lean", "_def.lean", "_program.lean", "_program_spec.lean"))
        if target.exists() and file.name.endswith("_proof_auto.lean"):
            generated = is_auto_template(target)
        if target.exists() and not generated:
            preserved.append(target.relative_to(ROOT).as_posix())
            continue
        # Header dependencies belong to that header's Spec only. A C model,
        # however, supplies names to both its Spec and its own VC statements.
        # Neither kind of dependency may leak into the layout or proof files.
        imports = None
        if file.name.endswith("_h_program_spec.lean"):
            imports = target.with_suffix(".imports")
        elif item.tool == "symexec" and file.name in (
            f"{item.stem}_c_program_spec.lean", f"{item.stem}_goal.lean"
        ):
            imports = destination / f"{item.stem}_c_program_spec.imports"
        if imports is not None and imports.is_file():
            # A library may export a namespace unrelated to its module path.
            # Open it only when explicitly requested.
            directives = imports.read_text(encoding="utf-8").splitlines()
            if any(not re.fullmatch(r"(?:open )?\w+(?:\.\w+)*", name) for name in directives):
                raise RuntimeError(f"Invalid Lean module or namespace in {imports}")
            contents = file.read_bytes()
            lines = contents.splitlines()
            opens = []
            for name in dict.fromkeys(directives):
                if name.startswith("open "):
                    if name.encode() not in lines:
                        opens.append(name.encode())
                    continue
                line = f"import {name}".encode()
                if line not in lines:
                    contents = line + b"\n" + contents
            if opens:
                namespace = re.search(rb"^namespace [^\r\n]+\r?\n", contents, re.MULTILINE)
                if not namespace:
                    raise RuntimeError(f"Missing Lean namespace in {file}")
                pos = namespace.end()
                contents = contents[:pos] + b"\n".join(opens) + b"\n" + contents[pos:]
            file.write_bytes(contents)
        publish_file(file, target)
        published.append(target.relative_to(ROOT).as_posix())
    return published, preserved


def generate(item, directory, timeout):
    directory.mkdir(parents=True)
    log_path = directory / "generation.log"
    started = time.monotonic()
    record = {"source": item.source, "tool": item.tool, "output": item.output,
              "log": str(log_path), "status": "failed"}
    try:
        if not (ROOT / item.source).is_file():
            raise FileNotFoundError(item.source)
        args = command(item, directory)
        record["command"] = args
        with log_path.open("wb") as log:
            result = subprocess.run(args, cwd=ROOT, stdout=log, stderr=subprocess.STDOUT,
                                    timeout=timeout)
        record["exit_code"] = result.returncode
        if result.returncode == 0:
            record["published"], record["preserved"] = publish(item, directory)
            record["status"] = "ok"
    except (OSError, RuntimeError, subprocess.TimeoutExpired) as error:
        record["error"] = str(error)
    record["seconds"] = round(time.monotonic() - started, 2)
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scope", choices=["all", *SCOPES], default="all")
    parser.add_argument("--sync-manifest", action="store_true")
    parser.add_argument("--list", action="store_true")
    parser.add_argument("--case", action="append", default=[])
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--timeout", type=float, default=3600)
    parser.add_argument("--bin-dir", type=Path)
    parser.add_argument("--report", type=Path, default=ROOT / ".tmp/lean-generation-report.json")
    options = parser.parse_args()
    if options.jobs < 1 or options.timeout <= 0:
        parser.error("--jobs and --timeout must be positive")
    if options.bin_dir:
        os.environ["QCP_BIN_DIR"] = str(options.bin_dir.resolve())
    inputs = sync_manifest() if options.sync_manifest else read_manifest()
    inputs = [i for i in inputs if not excluded(i.source)]
    if options.scope != "all":
        prefix = SCOPES[options.scope]
        legacy_output = "SimpleC/EE/" + prefix.removeprefix("QCP_examples/")
        inputs = [i for i in inputs if i.source.startswith(prefix)
                  or i.output.startswith(legacy_output)]
    if options.case:
        selected = {Path(p).as_posix() for p in options.case}
        unknown = selected - {i.source for i in inputs}
        if unknown:
            parser.error("Unknown or excluded input(s): " + ", ".join(sorted(unknown)))
        inputs = [i for i in inputs if i.source in selected]
    if options.list:
        for item in inputs:
            print(item.source)
        return 0
    scratch_parent = ROOT / ".tmp"
    scratch_parent.mkdir(exist_ok=True)
    scratch = Path(tempfile.mkdtemp(prefix="lean-generation-", dir=scratch_parent))
    options.report.parent.mkdir(parents=True, exist_ok=True)
    records = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=options.jobs) as pool:
        pending = [pool.submit(generate, item, scratch / str(index), options.timeout)
                   for index, item in enumerate(inputs)]
        for future in concurrent.futures.as_completed(pending):
            record = future.result()
            records.append(record)
            print(f"[{record['status']}] {len(records)}/{len(inputs)} {record['source']}", flush=True)
            # Readers must see a complete report while generation is running.
            pending_report = options.report.with_suffix(options.report.suffix + ".tmp")
            pending_report.write_text(json.dumps(sorted(records, key=lambda r: r["source"]),
                                                ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
            pending_report.replace(options.report)
    failed = sum(record["status"] != "ok" for record in records)
    print(f"Summary: {len(records) - failed} succeeded, {failed} failed. Report: {options.report}")
    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main())
