"""Registered strategy theory dependencies are staged without proof substitution."""
from pathlib import Path
import sys

import pytest

SCRIPTS = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(SCRIPTS / name) for name in ("verification-orchestrator", "vc-proving")]
from isabelle_backend import strategies as strategies
from isabelle_backend.generation import publication_targets


def state_for(root, dependencies):
    (root/'rules.strategies').write_text('rule',encoding='utf-8')
    return {"main_root": str(root), "task_kind": "strategy", "phase": "strategy-generation",
            "target_files": {"source_file": "rules.strategies", "formal_directory": "output",
                             "goal_file": "output/rules_strategy_goal.thy",
                             "proof_manual_file": "output/rules_strategy_proof.thy"},
            "backend_options": {"dependency_files": dependencies, "input_mode": "source-annotations",
                                "session": "Rules", "arch": "32", "endian": "big", "include": []}}


def test_strategy_version_uses_current_binary_layout_and_public_ml(tmp_path, monkeypatch):
    isa = tmp_path / "Isabelle"
    for name in ["ROOTS", "afp.lock.json", "CPredInterface/ROOT", "Library/Public.ML",
                 "Library/maintenance/Diagnostic.ML"]:
        path = isa / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(name, encoding="utf-8")
    monkeypatch.setattr(strategies, "__file__", str(tmp_path / ".agents/scripts/vc-proving/isabelle_backend/strategies.py"))
    source, config = tmp_path / "rule.strategies", tmp_path / "rule.tsv"
    source.write_text("rule", encoding="utf-8")
    config.write_text("interface_version\t1\n", encoding="utf-8")
    platform = "bin/windows/StrategyCheck.exe" if strategies.os.name == "nt" else "bin/linux/StrategyCheck"
    binary = tmp_path / platform
    binary.parent.mkdir(parents=True)
    binary.write_bytes(b"generator-one")
    monkeypatch.setattr(strategies, "parsed_strategy_sources", lambda *a, **k: [source])
    def inputs():
        return strategies.strategy_inputs(tmp_path, source, [], [], arch="32", endian="big")
    payload, first = inputs()
    assert "@generator/StrategyCheck" in payload["inputs"]
    assert not any("maintenance" in name for name in payload["inputs"])
    binary.write_bytes(b"generator-two")
    _, second = inputs()
    assert first != second
    (isa / "Library/maintenance/Diagnostic.ML").write_text("not a runtime input", encoding="utf-8")
    assert inputs()[1] == second
    (isa / "Library/Public.ML").write_text("changed runtime input", encoding="utf-8")
    assert inputs()[1] != second


def test_registered_support_is_copied_and_published(tmp_path, monkeypatch):
    source = tmp_path / "case_lib.thy"
    source.write_text("theory case_lib imports Main begin end", encoding="utf-8")
    (tmp_path / "header.h").write_text("", encoding="utf-8")
    state = state_for(tmp_path, [source.name, "header.h"])
    monkeypatch.setattr(strategies, "run_tool", lambda *a, **k: {"status": "passed"})
    output = tmp_path / "candidate"
    assert strategies.generate_strategy_candidate(state, output)["status"] == "passed"
    assert (output / source.name).read_bytes() == source.read_bytes()
    assert not (output / "header.h").exists()
    assert publication_targets(state)["strategy_support_0"] == "output/case_lib.thy"
    (output / source.name).write_text("different", encoding="utf-8")
    with pytest.raises(ValueError, match="preserving different"):
        strategies.generate_strategy_candidate(state, output)


@pytest.mark.parametrize("name", ["rules_strategy_goal.thy", "case_proof_manual.thy", "case_proof_lib.thy"])
def test_proof_or_contract_inputs_rejected(tmp_path, name):
    (tmp_path / name).write_text("", encoding="utf-8")
    with pytest.raises(ValueError):
        strategies.strategy_support_files(state_for(tmp_path, [name]))


def test_ambiguous_support_basenames_rejected(tmp_path):
    for directory in ("one", "two"):
        (tmp_path / directory).mkdir()
        (tmp_path / directory / "case_lib.thy").write_text("", encoding="utf-8")
    with pytest.raises(ValueError, match="collision"):
        strategies.strategy_support_files(state_for(tmp_path, ["one/case_lib.thy", "two/case_lib.thy"]))


def test_published_support_tampering_invalidates_dependency(tmp_path, monkeypatch):
    source = tmp_path / "case_lib.thy"
    source.write_text("original", encoding="utf-8")
    state = state_for(tmp_path, [source.name])
    state["phase"] = "done"
    state["backend_options"]["strategy_version"] = "version"
    monkeypatch.setattr(strategies, "strategy_inputs", lambda *a, **k: ({}, "version"))
    assert strategies.strategy_input_errors(state)
    (tmp_path / "output").mkdir()
    copy = tmp_path / "output/case_lib.thy"
    copy.write_bytes(source.read_bytes())
    assert not strategies.strategy_input_errors(state)
    copy.write_text("changed", encoding="utf-8")
    assert strategies.strategy_input_errors(state)


def test_registered_support_is_not_an_editable_case_library(tmp_path, monkeypatch):
    from controller_state import _current_files_errors, _formal_case_lib_is_active
    (tmp_path / 'rules_lib.thy').write_text('theory rules_lib imports Main begin end', encoding='utf-8')
    state = state_for(tmp_path, ['rules_lib.thy'])
    state['formal_case_lib_policy'] = 'absent'
    state['target_files']['formal_case_lib'] = 'output/rules_lib.thy'
    (tmp_path / 'output').mkdir()
    for relative in state['target_files'].values():
        path = tmp_path / relative
        if path.suffix:
            path.write_text('readable source', encoding='utf-8')
    monkeypatch.setattr(strategies, 'strategy_input_errors', lambda _: [])
    assert not _formal_case_lib_is_active(state)
    assert not _current_files_errors(state)
    state['backend_options']['dependency_files'] = []
    assert 'formal_case_lib must remain absent' in str(_current_files_errors(state))


def test_support_only_directory_does_not_claim_existing_proofs(tmp_path):
    source = tmp_path / "case_lib.thy"
    source.write_text("theory case_lib imports Main begin end", encoding="utf-8")
    state = state_for(tmp_path, [source.name])
    state["backend_options"]["strategy_layout"] = strategies.STRATEGY_LAYOUT
    output = tmp_path / "candidate"
    output.mkdir()
    (output / source.name).write_bytes(source.read_bytes())
    expected = {role: None for role in publication_targets(state)}
    expected["strategy_support_0"] = source.read_bytes()
    strategies.preserve_strategy_proof(state, output, expected)
    assert (output / source.name).read_bytes() == source.read_bytes()


def test_support_only_directory_rejects_changed_input(tmp_path):
    source = tmp_path / "case_lib.thy"
    source.write_text("source", encoding="utf-8")
    state = state_for(tmp_path, [source.name])
    output = tmp_path / "candidate"
    output.mkdir()
    (output / source.name).write_bytes(b"different")
    with pytest.raises(ValueError, match="support differs"):
        strategies.preserve_strategy_proof(state, output, {"strategy_support_0": b"source"})


@pytest.mark.parametrize("role", ["goal_file", "goal_check_file", "proof_manual_file", "ROOT"])
def test_unregistered_generated_strategy_still_rejected(tmp_path, role):
    state = state_for(tmp_path, [])
    state["backend_options"]["strategy_layout"] = strategies.STRATEGY_LAYOUT
    (tmp_path / "output").mkdir()
    with pytest.raises(ValueError, match="not registered"):
        strategies.preserve_strategy_proof(state, tmp_path / "candidate", {role: b"existing"})
