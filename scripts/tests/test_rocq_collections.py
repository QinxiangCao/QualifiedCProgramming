"""Check tracked Rocq outputs against the shared generation task inventory."""
from collections import Counter
from pathlib import Path
import re
import sys

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import generation_tasks as tasks

sys.path.insert(0, str(tasks.ROOT / ".agents/scripts/vc-proving"))
from proof_manual_utils import (incomplete_proof_markers, lib_contract_errors,
                                mask_coq_strings, strip_coq_comments)


@pytest.fixture(scope="module")
def vcs():
    return tasks.discover_vcs()


@pytest.mark.parametrize("collection", [
    "LLM_bench/Algorithms", "LLM_bench/Codeforces", "LLM_bench/Data_structures",
    "LLM_bench/Engineering", "LLM_bench/NOIP",
])
def test_collection_outputs(collection, vcs):
    source = tasks.SOURCES / collection
    cases = [task for task in vcs if source in task.source.parents]
    inputs = {path.relative_to(tasks.ROOT).as_posix()
              for path in (tasks.ROOT / source).rglob("*")
              if path.suffix in (".c", ".strategies")
              and path.relative_to(tasks.ROOT / tasks.SOURCES).as_posix() not in tasks.EXCLUDED}
    assert cases
    assert {task.source.as_posix() for task in cases} == inputs

    # Compare actual names as strings so Windows also catches case mismatches.
    proofs = tasks.ROOT / tasks.output_directory(source)
    actual = {path.relative_to(tasks.ROOT).as_posix() for path in proofs.rglob("*.v")}
    folded = {name.casefold() for name in actual}
    required = {item.source.as_posix() for task in cases for item in tasks.outputs(task)
                if not item.optional or item.source.as_posix().casefold() in folded}
    assert not required - actual
    assert {p for p in actual if p.endswith("_goal_check.v")} == {
        p for p in required if p.endswith("_goal_check.v")
    }
    for path in proofs.rglob("*_proof_manual.v"):
        markers = incomplete_proof_markers(path.read_text(encoding="utf-8"))
        admitted = [m["line"] for m in markers if m["kind"] == "Admitted"]
        assert not admitted, (path, admitted)


# Opt in collections with independent libraries and locally declared proofs.
# Other collections can re-export lemmas or use generated program definitions.
INDEPENDENT_COLLECTIONS = ["LLM_bench/Data_structures", "LLM_bench/NOIP"]


@pytest.mark.parametrize("collection", INDEPENDENT_COLLECTIONS)
def test_independent_case_libraries(collection, vcs):
    source = tasks.SOURCES / collection
    proofs = tasks.ROOT / tasks.output_directory(source)
    forbidden = set()
    for task in vcs:
        if source not in task.source.parents:
            continue
        for item in tasks.outputs(task):
            if item.optional and not (tasks.ROOT / item.source).exists():
                continue
            module = tasks.logic_path(task.source.parent) + "." + item.source.stem
            forbidden.update(module.split(".", i)[-1] for i in range(module.count(".") + 1))
    for path in proofs.rglob("*_lib.v"):
        errors = lib_contract_errors(path.read_text(encoding="utf-8"), forbidden_modules=forbidden)
        assert not errors, (path, errors)


def rocq_code(path):
    return mask_coq_strings(strip_coq_comments(path.read_text(encoding="utf-8")))


@pytest.mark.parametrize("collection", INDEPENDENT_COLLECTIONS)
def test_local_proof_declarations(collection):
    proofs = tasks.ROOT / tasks.output_directory(tasks.SOURCES / collection)
    for auto in proofs.rglob("*_proof_auto.v"):
        stem = auto.name.removesuffix("_proof_auto.v")
        goal = auto.with_name(stem + "_goal.v")
        manual = auto.with_name(stem + "_proof_manual.v")
        required = set(re.findall(r"^\s*(?:Axiom|Parameter)\s+(proof_of_\w+)\b",
                                  rocq_code(goal), re.M))
        declared = Counter(re.findall(r"^\s*(?:Lemma|Theorem)\s+(proof_of_\w+)\b",
                                      rocq_code(auto) + "\n" + rocq_code(manual), re.M))
        invalid = {name: declared[name] for name in required if declared[name] != 1}
        assert not invalid, (goal, invalid)
