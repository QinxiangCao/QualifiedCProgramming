"""Inventory and publication boundaries for generation-only Lean refreshes."""
from pathlib import Path
import subprocess
import sys

import pytest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
import binaries
import generate_lean as lean
import generation_tasks as rocq


def test_lean_inventory_matches_rocq_without_applications():
    items = lean.read_manifest()
    for discover, tool in ((rocq.discover_programs, "symexec"),
                           (rocq.discover_strategies, "StrategyCheck")):
        expected = {task.source.as_posix() for task in discover()
                    if task.source.parts[1] != "Applications_human"}
        if tool == "StrategyCheck":
            expected |= {p.relative_to(ROOT).as_posix()
                         for p in (ROOT / rocq.BUILTIN_SOURCES).glob("*.strategies")
                         if rocq.is_builtin_snapshot(p)}
        actual = {i.source for i in items if i.tool == tool and i.source.startswith("QCP_examples/")}
        assert actual == expected
    assert not any(lean.excluded(i.source) for i in items)


def test_lean_uses_shared_exclusions_without_sync(monkeypatch):
    source = "QCP_examples/demo.c"
    assert not lean.excluded(source)
    monkeypatch.setattr(rocq, "EXCLUDED", rocq.EXCLUDED | {"demo.c"})
    assert lean.excluded(source)
    assert lean.excluded("QCP_examples/Applications_human/demo.c")


@pytest.mark.parametrize("source", [
    "QCP_examples/LLM_bench/Data_structures/union_find/union_find.c",
    "QCP_examples/LLM_bench/Codeforces/examples_shard03/P001_110A_nearly_lucky_number.c",
    "QCP_examples/Applications_human/typeinfer_rc/typeinfer_rc.c",
])
def test_explicit_case_cannot_bypass_exclusions(source):
    result = subprocess.run([sys.executable, str(ROOT / "scripts/generate_lean.py"),
                             "--list", "--case", source],
                            cwd=ROOT, capture_output=True, text=True, timeout=30)
    assert result.returncode == 2
    assert "Unknown or excluded input" in result.stderr
    assert not result.stdout


def test_sync_removes_stale_entries_and_preserves_aliases(tmp_path, monkeypatch):
    monkeypatch.setattr(lean, "ROOT", tmp_path)
    manifest = tmp_path / "manifest.txt"
    monkeypatch.setattr(lean, "MANIFEST", manifest)
    monkeypatch.setattr(rocq, "EXCLUDED", {"draft.c"})
    sources = tmp_path / "QCP_examples"
    sources.mkdir()
    for name in ("demo.c", "draft.c"):
        (sources / name).write_text("void demo(void) {}")
    old = [lean.Input("symexec", "QCP_examples/" + name, "SimpleC/EE", stem)
           for name, stem in (("demo.c", "custom_alias"), ("draft.c", "draft"),
                              ("deleted.c", "deleted"))]
    original_reader = lean.read_manifest
    monkeypatch.setattr(lean, "read_manifest", lambda: original_reader(manifest)
                        if manifest.exists() else old)
    result = lean.sync_manifest()
    assert result == [old[0]]


def test_missing_pinned_binary_does_not_fall_back(tmp_path, monkeypatch):
    monkeypatch.setenv("QCP_BIN_DIR", str(tmp_path))
    monkeypatch.setattr(binaries.shutil, "which", lambda _: "unrelated-old-tool")
    with pytest.raises(FileNotFoundError, match="Requested generator"):
        binaries.find_binary("symexec")


def test_shared_library_output_namespaces():
    assert lean.default_output("QCP_examples/verification/builtin/common.strategies") == "SimpleC/Verification/BuiltIn"
    assert lean.default_output("QCP_examples/stdlib/stdlib.strategies") == "SimpleC/stdlib"


def item():
    return lean.Input("symexec", "QCP_examples/demo.c", "SimpleC/EE", "demo")


def test_success_refreshes_definitions_without_overwriting_proofs(tmp_path, monkeypatch):
    monkeypatch.setattr(lean, "ROOT", tmp_path)
    target = tmp_path / "Lean/examples/SimpleC/EE"
    target.mkdir(parents=True)
    for suffix in ("goal", "goal_check", "def", "proof_auto", "proof_manual"):
        (target / f"demo_{suffix}.lean").write_text("existing " + suffix)
    candidate = tmp_path / "candidate"
    candidate.mkdir()
    for suffix in ("goal", "goal_check", "def", "proof_auto", "proof_manual"):
        (candidate / f"demo_{suffix}.lean").write_text("generated " + suffix)
    lean.publish(item(), candidate)
    for suffix in ("goal", "goal_check", "def"):
        assert (target / f"demo_{suffix}.lean").read_text() == "generated " + suffix
    for suffix in ("proof_auto", "proof_manual"):
        assert (target / f"demo_{suffix}.lean").read_text() == "existing " + suffix


def test_partial_success_cannot_publish(tmp_path, monkeypatch):
    monkeypatch.setattr(lean, "ROOT", tmp_path)
    candidate = tmp_path / "candidate"
    candidate.mkdir()
    (candidate / "demo_goal.lean").write_text("partial")
    with pytest.raises(RuntimeError, match="Missing generated output"):
        lean.publish(item(), candidate)
    assert not (tmp_path / "Lean/examples").exists()


def manual_policy_fixture(tmp_path, monkeypatch):
    monkeypatch.setattr(lean, "ROOT", tmp_path)
    monkeypatch.setattr(lean, "PREFER_MANUAL_FIELDS", {
        "QCP_examples/demo.c": {"proof_of_loop": "proved_loop"},
    })
    destination = tmp_path / "Lean/examples/SimpleC/EE"
    destination.mkdir(parents=True)
    manual = destination / "demo_proof_manual.lean"
    manual.write_text("theorem proved_loop : True := by trivial\n", encoding="utf-8")
    candidate = tmp_path / "candidate"
    candidate.mkdir()
    (candidate / "demo_goal.lean").write_text(
        "structure VC_Correct where\n  proof_of_loop : True\n  proof_of_other : True\n", encoding="utf-8")
    (candidate / "demo_goal_check.lean").write_text(
        "import SimpleC.EE.demo_proof_manual\n"
        "def VC_Correctness : VC_Correct where\n"
        "  proof_of_loop := SimpleC.EE.demo_proof_auto.proof_of_loop\n"
        "  proof_of_other := SimpleC.EE.demo_proof_auto.proof_of_other\n", encoding="utf-8")
    return destination, candidate, manual


def test_manual_policy_preserves_full_interface_and_other_owners(tmp_path, monkeypatch):
    destination, candidate, manual = manual_policy_fixture(tmp_path, monkeypatch)
    old_manual = manual.read_bytes()
    old_goal = (candidate / "demo_goal.lean").read_bytes()
    lean.publish(item(), candidate)
    checker = (destination / "demo_goal_check.lean").read_text(encoding="utf-8")
    assert "proof_of_loop := SimpleC.EE.demo_proof_manual.proved_loop\n" in checker
    assert "  proof_of_other := SimpleC.EE.demo_proof_auto.proof_of_other\n" in checker
    assert "def VC_Correctness : VC_Correct where" in checker
    assert manual.read_bytes() == old_manual
    assert (destination / "demo_goal.lean").read_bytes() == old_goal
    lean.publish(item(), candidate)
    assert (destination / "demo_goal_check.lean").read_text(encoding="utf-8") == checker


def test_manual_policy_follows_imported_case_parts(tmp_path, monkeypatch):
    destination, candidate, manual = manual_policy_fixture(tmp_path, monkeypatch)
    manual.write_text("import SimpleC.EE.demo_manual_return\n", encoding="utf-8")
    (destination / "demo_manual_return.lean").write_text(
        "import SimpleC.EE.demo_manual_commit\n", encoding="utf-8")
    (destination / "demo_manual_commit.lean").write_text(
        "theorem proved_loop : True := by trivial\n", encoding="utf-8")
    lean.publish(item(), candidate)
    assert "demo_proof_manual.proved_loop" in (destination / "demo_goal_check.lean").read_text()


def test_excluded_checker_refresh_preserves_goals_and_proofs(tmp_path, monkeypatch):
    destination, candidate, manual = manual_policy_fixture(tmp_path, monkeypatch)
    monkeypatch.setattr(lean, "MANUAL_CHECKER_INPUTS", {item().source: item()})
    for suffix in ("goal", "goal_check"):
        data = (candidate / f"demo_{suffix}.lean").read_text(encoding="utf-8")
        data = data.replace("SimpleC.EE.demo_proof_auto.proof_of_loop", "proof_of_loop")
        (destination / f"demo_{suffix}.lean").write_text(data, encoding="utf-8")
    auto = destination / "demo_proof_auto.lean"
    auto.write_bytes(b"existing automatic source")
    protected = {p: p.read_bytes() for p in [manual, auto, destination / "demo_goal.lean"]}
    checker = lean.refresh_manual_checker(item().source)
    assert "proof_of_loop := SimpleC.EE.demo_proof_manual.proved_loop" in checker.read_text()
    assert all(p.read_bytes() == value for p, value in protected.items())
    with pytest.raises(KeyError):
        lean.refresh_manual_checker("QCP_examples/not-configured.c")


@pytest.mark.parametrize("other", ["demo_manual_unimported", "other_manual_part", "demo_proof_auto"])
def test_manual_policy_cannot_use_unreachable_or_nonmanual_declarations(tmp_path, monkeypatch, other):
    destination, candidate, manual = manual_policy_fixture(tmp_path, monkeypatch)
    manual.write_text("" if other == "demo_manual_unimported" else f"import SimpleC.EE.{other}\n", encoding="utf-8")
    (destination / (other + ".lean")).write_text("theorem proved_loop : True := by trivial\n", encoding="utf-8")
    with pytest.raises(RuntimeError, match="Missing public manual proof"):
        lean.publish(item(), candidate)
    assert not (destination / "demo_goal_check.lean").exists()


@pytest.mark.parametrize("missing", ["manual", "helper", "field", "assignment"])
def test_manual_policy_rejects_stale_configuration_before_publication(tmp_path, monkeypatch, missing):
    destination, candidate, manual = manual_policy_fixture(tmp_path, monkeypatch)
    if missing == "manual":
        manual.unlink()
    elif missing == "helper":
        manual.write_text("theorem other : True := by trivial\n", encoding="utf-8")
    elif missing == "field":
        (candidate / "demo_goal.lean").write_text("structure VC_Correct where\n", encoding="utf-8")
    else:
        (candidate / "demo_goal_check.lean").write_text("def VC_Correctness := 0\n", encoding="utf-8")
    with pytest.raises(RuntimeError):
        lean.publish(item(), candidate)
    assert not (destination / "demo_goal_check.lean").exists()


def test_failed_file_replacement_keeps_previous_contents(tmp_path, monkeypatch):
    source, target = tmp_path / "candidate.lean", tmp_path / "goal.lean"
    source.write_bytes(b"complete new contents")
    target.write_bytes(b"previous contents")
    def fail_replace(pending, destination):
        assert Path(pending).read_bytes() == source.read_bytes()
        raise OSError("replacement failed")
    monkeypatch.setattr(lean.os, "replace", fail_replace)
    with pytest.raises(OSError, match="replacement failed"):
        lean.publish_file(source, target)
    assert target.read_bytes() == b"previous contents"
    assert not list(tmp_path.glob("goal.lean.*.tmp"))


def test_identical_file_needs_no_replacement(tmp_path, monkeypatch):
    source, target = tmp_path / "candidate.lean", tmp_path / "goal.lean"
    source.write_bytes(b"same contents")
    target.write_bytes(source.read_bytes())
    def unexpected_replace(*args):
        pytest.fail("unchanged generated output should not be replaced")
    monkeypatch.setattr(lean.os, "replace", unexpected_replace)
    lean.publish_file(source, target)


@pytest.mark.parametrize("body,refresh", [("sorry", True), ("exact reviewed_proof", False)])
def test_auto_scaffold_refresh_preserves_actual_proofs(tmp_path, monkeypatch, body, refresh):
    monkeypatch.setattr(lean, "ROOT", tmp_path)
    target = tmp_path / "Lean/examples/SimpleC/EE"
    target.mkdir(parents=True)
    old = ("import SimpleC.EE.demo_goal\n\nset_option linter.unusedVariables false\n\n"
           "namespace SimpleC.EE.demo_proof_auto\n\n"
           "theorem proof_of_old : SimpleC.EE.demo_goal.old := by\n"
           f"  {body}\n\n\nend SimpleC.EE.demo_proof_auto\n")
    auto = target / "demo_proof_auto.lean"
    auto.write_text(old, encoding="utf-8")
    candidate = tmp_path / "candidate"
    candidate.mkdir()
    for suffix in ("goal", "goal_check"):
        (candidate / f"demo_{suffix}.lean").write_text("new generated output")
    new = old.replace("proof_of_old", "proof_of_new").replace("demo_goal.old", "demo_goal.new")
    (candidate / auto.name).write_text(new, encoding="utf-8")
    lean.publish(item(), candidate)
    assert auto.read_text(encoding="utf-8") == (new if refresh else old)


def test_failed_process_cannot_publish_even_complete_outputs(tmp_path, monkeypatch):
    monkeypatch.setattr(lean, "ROOT", tmp_path)
    source = tmp_path / "QCP_examples/demo.c"
    source.parent.mkdir()
    source.write_text("void demo(void) {}")
    candidate = tmp_path / "candidate"
    monkeypatch.setattr(lean, "command", lambda *_: ["fake-generator"])
    def fail(*args, **kwargs):
        for suffix in ("goal", "goal_check", "proof_manual"):
            (candidate / f"demo_{suffix}.lean").write_text("failed output")
        return subprocess.CompletedProcess(args[0], 1)
    monkeypatch.setattr(lean.subprocess, "run", fail)
    result = lean.generate(item(), candidate, 10)
    assert result["status"] == "failed"
    assert not (tmp_path / "Lean/examples").exists()
