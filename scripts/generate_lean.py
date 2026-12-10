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

# Explicitly reviewed public fields whose complete proofs remain in manual.
# This is separate from Rocq's helper names: Lean modules have independent owners.
PREFER_MANUAL_FIELDS: dict[str, dict[str, str]] = {
    "QCP_examples/LLM_bench/Engineering/string/memchr.c": {
        "proof_of_memchr_entail_wit_2": "proof_of_memchr_entail_wit_2",
    },
    "QCP_examples/LLM_bench/Engineering/string/search.c": {
        "proof_of_memchr_entail_wit_2": "proof_of_memchr_entail_wit_2",
    },
    "QCP_examples/LLM_bench/Codeforces/examples_shard00/P010_48A_rock_paper_scissors.c": {
        "proof_of_solver_entail_wit_2_1": "proof_of_solver_entail_wit_2_1",
        "proof_of_solver_entail_wit_2_2": "proof_of_solver_entail_wit_2_2",
    },
    "QCP_examples/LLM_bench/Codeforces/examples_shard09/P005_707A_brains_photos.c": {
        "proof_of_solver_entail_wit_2": "proof_of_solver_entail_wit_2",
    },
    "QCP_examples/LLM_bench/Codeforces/examples_shard09/P002_1382A_common_subsequence.c": {
        "proof_of_solver_entail_wit_5": "proof_of_solver_entail_wit_5",
    },
    "QCP_examples/LLM_bench/Codeforces/examples_shard09/P004_2008B_square_or_not.c": {
        "proof_of_solver_entail_wit_1": "proof_of_solver_entail_wit_1",
        "proof_of_solver_entail_wit_7_5": "proof_of_solver_entail_wit_7_5",
    },
    "QCP_examples/LLM_bench/Codeforces/examples_shard09/P018_1382B_sequential_nim.c": {
        "proof_of_solver_entail_wit_2": "proof_of_solver_entail_wit_2",
    },
    "QCP_examples/LLM_bench/Codeforces/examples_shard00/P063_1977C_nikita_and_lcm.c": {
        "proof_of_solver_entail_wit_1": "proof_of_solver_entail_wit_1",
    },
    "QCP_examples/LLM_bench/Codeforces/examples_shard09/P053_1594D_the_number_of_imposters.c": {
        "proof_of_solver_entail_wit_14_3": "proof_of_solver_entail_wit_14_3",
    },
    "QCP_examples/LLM_bench/Codeforces/examples_shard00/P025_1207B_square_filling.c": {
        "proof_of_solver_entail_wit_2": "proof_of_solver_entail_wit_2",
        "proof_of_solver_entail_wit_8": "proof_of_solver_entail_wit_8",
    },
    "QCP_examples/LLM_bench/Codeforces/examples_shard09/P066_1288D_minimax_problem.c": {
        "proof_of_feasible_entail_wit_8": "proof_of_feasible_entail_wit_8",
    },
    "QCP_examples/LLM_bench/Codeforces/examples_shard09/P083_938E_max_history.c": {
        "proof_of_solver_entail_wit_6": "proof_of_solver_entail_wit_6",
    },
    "QCP_examples/LLM_bench/Codeforces/examples_shard09/P020_433A_kitahara_harukis_gift.c": {
        "proof_of_solver_entail_wit_7": "proof_of_solver_entail_wit_7",
        "proof_of_solver_entail_wit_11": "proof_of_solver_entail_wit_11",
    },
    "QCP_examples/LLM_bench/Codeforces/examples_shard00/P047_1523C_compression_and_expansion.c": {
        "proof_of_solver_entail_wit_7": "proof_of_solver_entail_wit_7",
    },
    "QCP_examples/LLM_bench/Algorithms/choosing_inns/choosing_inns.c": {
        "proof_of_initCounts_return_wit_1": "proof_of_initCounts_return_wit_1",
    },
    "QCP_examples/LLM_bench/Algorithms/concatenating_numbers/concatenating_numbers.c": {
        "proof_of_quicksort_numbers_entail_wit_10": "proof_of_quicksort_numbers_entail_wit_10",
    },
    "QCP_examples/LLM_bench/Algorithms/energy_necklace/energy_necklace.c": {
        "proof_of_energyNecklace_entail_wit_13": "proof_of_energyNecklace_entail_wit_13",
        "proof_of_energyNecklace_entail_wit_21": "proof_of_energyNecklace_entail_wit_21",
    },
    "QCP_examples/LLM_bench/Codeforces/examples_shard00/P030_1113B_sasha_and_magnetic_machines.c": {
        "proof_of_solver_entail_wit_4": "proof_of_solver_entail_wit_4",
    },
    "QCP_examples/LLM_bench/Codeforces/examples_shard09/P037_1266C_diverse_matrix.c": {
        "proof_of_solver_entail_wit_2": "proof_of_solver_entail_wit_2",
    },
    "QCP_examples/LLM_bench/Codeforces/examples_shard09/P044_837C_two_seals.c": {
        "proof_of_solver_entail_wit_2": "proof_of_solver_entail_wit_2",
        "proof_of_solver_entail_wit_3": "proof_of_solver_entail_wit_3",
        "proof_of_solver_entail_wit_4": "proof_of_solver_entail_wit_4",
    },
    "QCP_examples/LLM_bench/Codeforces/examples_shard09/P047_1582D_vupsen_pupsen_and_0.c": {
        "proof_of_solver_entail_wit_4_1": "proof_of_solver_entail_wit_4_1",
        "proof_of_solver_entail_wit_4_2": "proof_of_solver_entail_wit_4_2",
    },
    "QCP_examples/LLM_bench/Codeforces/examples_shard09/P096_1436F_sum_over_subsets.c": {
        "proof_of_solver_entail_wit_5": "proof_of_solver_entail_wit_5",
    },
    "QCP_examples/QCP_demos_tutorial/given_mark.c": {
        "proof_of_given_of_marked_call_entail_wit_2": "proof_of_given_of_marked_call_entail_wit_2",
        "proof_of_given_of_marked_call_return_wit_1": "proof_of_given_of_marked_call_return_wit_1",
    },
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


# These existing compatibility goals are deliberately excluded from C generation.
# Their checker may be refreshed without adding them to the generation manifest.
MANUAL_CHECKER_INPUTS = {
    "QCP_examples/LLM_bench/Codeforces/examples_shard00/P025_1207B_square_filling.c": Input(
        "symexec",
        "QCP_examples/LLM_bench/Codeforces/examples_shard00/P025_1207B_square_filling.c",
        "SimpleC/EE/LLM_bench/Codeforces/examples_shard00",
        "P025_1207B_square_filling",
    ),
}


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
        args += rocq.EXTRA_ARGS.get(source.relative_to("QCP_examples").as_posix(), [])
    return args


def is_auto_template(path):
    """Recognize the generator's exact sorry-only scaffold, not reviewed proofs."""
    return re.fullmatch(
        r"import ([\w.]+)\n\nset_option linter\.unusedVariables false\n\n"
        r"namespace ([\w.]+)\n\n"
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


def manual_proof_sources(item, manual):
    """Read the root manual and its imported, case-local proof parts only."""
    directory = manual.parent
    prefix = item.output.replace("/", ".") + "."
    stem = item.generated_stem
    pending, visited, contents = [manual], set(), []
    while pending:
        path = pending.pop()
        if path in visited:
            continue
        visited.add(path)
        text = path.read_text(encoding="utf-8")
        contents.append(text)
        for line in text.splitlines():
            if not line.startswith("import "):
                continue
            for module in line[7:].split("--", 1)[0].split():
                if not module.startswith(prefix):
                    continue
                name = module[len(prefix):]
                if (name == stem + "_proof_manual" or
                    name.startswith(stem + "_proof_manual_") or
                    name.startswith(stem + "_manual_")) and "." not in name:
                    pending.append(directory / (name + ".lean"))
    return "\n".join(contents)


def apply_manual_field_policy(item, candidate):
    """Keep checked manual proofs attached to the full generated public interface."""
    selected = PREFER_MANUAL_FIELDS.get(item.source, {})
    if not selected:
        return
    stem = item.generated_stem
    namespace = item.output.replace("/", ".")
    checker = candidate / (stem + "_goal_check.lean")
    goal = candidate / (stem + "_goal.lean")
    manual = ROOT / "Lean/examples" / item.output / (stem + "_proof_manual.lean")
    if not manual.is_file():
        raise RuntimeError(f"Missing reviewed manual module: {manual}")
    manual_text = manual_proof_sources(item, manual)
    required = set(re.findall(r"^\s+(proof_of_\w+)\s*:", goal.read_text(encoding="utf-8"), re.M))
    text = checker.read_text(encoding="utf-8")
    auto_module = namespace + "." + stem + "_proof_auto"
    manual_module = namespace + "." + stem + "_proof_manual"
    for field, helper in selected.items():
        if field not in required:
            raise RuntimeError(f"Manual preference is not a required field: {field}")
        if not re.search(r"^(?:theorem|lemma)\s+" + re.escape(helper) + r"\s*:", manual_text, re.M):
            raise RuntimeError(f"Missing public manual proof: {manual_module}.{helper}")
        pattern = re.compile(r"^(\s+" + re.escape(field) + r"\s*:=\s*)(?:" +
                             re.escape(auto_module + "." + field) + "|" +
                             re.escape(manual_module + "." + helper) + "|" +
                             re.escape(field) + r")[ \t]*$", re.M)
        text, count = pattern.subn(lambda m: m[1] + manual_module + "." + helper, text)
        if count != 1:
            raise RuntimeError(f"Expected one generated assignment for manual field {field}, got {count}")
    checker.write_text(text, encoding="utf-8")


def refresh_manual_checker(source):
    """Refresh only an explicitly listed, excluded compatibility checker."""
    item = MANUAL_CHECKER_INPUTS[source]
    directory = ROOT / "Lean/examples" / item.output
    with tempfile.TemporaryDirectory(prefix="lean-checker-") as temporary:
        candidate = Path(temporary)
        for suffix in ("_goal.lean", "_goal_check.lean"):
            name = item.generated_stem + suffix
            (candidate / name).write_bytes((directory / name).read_bytes())
        apply_manual_field_policy(item, candidate)
        name = item.generated_stem + "_goal_check.lean"
        publish_file(candidate / name, directory / name)
    return directory / name


def publish(item, candidate):
    for suffix in ("_goal.lean", "_goal_check.lean"):
        if not (candidate / (item.generated_stem + suffix)).is_file():
            raise RuntimeError(f"Missing generated output: {item.generated_stem}{suffix}")
    apply_manual_field_policy(item, candidate)
    destination = ROOT / "Lean/examples" / item.output
    destination.mkdir(parents=True, exist_ok=True)
    published, preserved = [], []
    for file in sorted(candidate.glob("*.lean")):
        target = destination / file.name
        generated = file.name.endswith(("_goal.lean", "_goal_check.lean", "_def.lean"))
        if target.exists() and file.name.endswith("_proof_auto.lean"):
            generated = is_auto_template(target)
        if target.exists() and not generated:
            preserved.append(target.relative_to(ROOT).as_posix())
            continue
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
