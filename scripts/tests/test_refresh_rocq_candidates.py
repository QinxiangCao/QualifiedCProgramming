"""Shared program/spec ownership and preservation during isolated refreshes."""

import json
from pathlib import Path
import sys

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import generation_tasks as tasks
import refresh_rocq_candidates as refresh
from refresh_rocq_candidates import publication_items


def result(source, destination, digest, manual=False):
    return {"source": source, "exit_code": 0, "files": [
        {"destination": destination, "after": digest, "manual": manual}]}


def test_candidate_preserves_generated_checker_and_hash(tmp_path, monkeypatch):
    task = tasks.ProgramVC(tasks.SOURCES / "stdlib/glibc/available.c")
    out = tmp_path / "case"
    check = out / "available_goal_check.v"

    def command(task, *, output, manual_templates):
        for item in tasks.outputs(task):
            if not item.optional:
                (output / item.candidate).write_text("", encoding="utf-8")
        check.write_text(
            "From SimpleC.EE.stdlib.glibc Require Import available_goal "
            "available_proof_auto available_proof_manual.\n"
            "Module VC_Correctness : VC_Correct.\n"
            "  Include available_proof_auto.\n"
            "  Include available_proof_manual.\nEnd VC_Correctness.\n",
            encoding="utf-8",
        )
        return [sys.executable, "-c", "pass"], None

    monkeypatch.setattr(refresh, "command", command)
    record = refresh.generate_one(task, out)
    item = next(i for i in record["files"] if Path(i["candidate"]) == check)
    assert "  Include available_proof_auto." in check.read_text(encoding="utf-8")
    assert item["after"] == refresh.digest(check)


def test_audit_reports_stale_goals_without_replacing_proofs(tmp_path, monkeypatch):
    task = tasks.ProgramVC(tasks.SOURCES / "demo/example.c")
    directory = tasks.output_directory(task.source.parent)
    audit = tmp_path / "audit"
    files = [item for item in tasks.outputs(task) if not item.optional]
    (tmp_path / directory).mkdir(parents=True)
    for item in files:
        (tmp_path / item.source).write_text("original", encoding="utf-8")

    def command(task, *, output, manual_templates):
        assert manual_templates
        for item in files:
            content = "original" if item.source.name == "example_goal_check.v" else "candidate"
            (output / item.candidate).write_text(content, encoding="utf-8")
        return [sys.executable, "-c", "pass"], None

    monkeypatch.setattr(refresh, "ROOT", tmp_path)
    monkeypatch.setattr(refresh, "discover_vcs", lambda: [task])
    monkeypatch.setattr(refresh, "command", command)
    monkeypatch.setattr(sys, "argv", ["refresh", "--collection", "demo", "--audit-root", str(audit)])
    assert refresh.main() == 0
    summary = json.loads((audit / "summary.json").read_text(encoding="utf-8"))
    assert set(summary["changed"]) == {
        (directory / "example_goal.v").as_posix(),
        (directory / "example_proof_auto.v").as_posix(),
    }
    assert summary["preserved_manual"] == [(directory / "example_proof_manual.v").as_posix()]
    for item in files:
        assert (tmp_path / item.source).read_text(encoding="utf-8") == "original"
    with pytest.raises(FileExistsError):
        refresh.main()


@pytest.mark.parametrize("suffix", ["_c_program.v", "_c_program_spec.v"])
def test_translation_unit_owns_its_program_and_specs(suffix):
    destination = "Rocq/examples/demo/sll" + suffix
    program = result("demo/sll.c", destination, "program")
    strategy = result("demo/sll.strategies", destination, "headers-only")
    assert publication_items([strategy, program]) == program["files"]


def test_unrelated_shared_header_conflict_is_not_silently_resolved():
    destination = "Rocq/examples/demo/node_h_program.v"
    with pytest.raises(ValueError, match="Unresolved shared"):
        publication_items([result("demo/a.c", destination, "a"),
                           result("demo/b.c", destination, "b")])


@pytest.mark.parametrize("destination", ["node_h_program.v", "node_program_spec.v"])
def test_header_owner_is_not_replaced_by_a_consumer(destination):
    with pytest.raises(ValueError, match="Unresolved shared"):
        publication_items([result("demo/node.c", destination, "consumer"),
                           result("demo/node.strategies", destination, "header")])


def test_different_strategy_stem_cannot_replace_program():
    with pytest.raises(ValueError, match="Unresolved shared"):
        publication_items([result("demo/a.c", "a_c_program.v", "program"),
                           result("demo/b.strategies", "a_c_program.v", "strategy")])


def test_manual_is_never_a_publication_candidate():
    assert publication_items([result("demo/sll.c", "sll_proof_manual.v", "template", True)]) == []


def test_failed_generation_blocks_publication():
    with pytest.raises(ValueError, match="Failed generation"):
        publication_items([{"exit_code": 1}])
