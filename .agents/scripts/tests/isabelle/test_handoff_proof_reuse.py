"""Proof references reach Isabelle owners without changing Rocq handoffs."""
import copy
import json
from pathlib import Path
import sys
from types import SimpleNamespace

import pytest

SCRIPTS = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(SCRIPTS / name) for name in ("verification-orchestrator", "vc-proving")]

import controller_invocations
import controller_rounds
from isabelle_backend.proving import render_handoff


def invocation(_state, command, *args):
    return {"argv": [command, *args], "cwd": "unused"}


def assignment(path):
    return json.loads(path.read_text(encoding="utf-8").split("```json\n", 1)[1].split("\n```", 1)[0])


@pytest.mark.parametrize("hints", [[], ['Read-only proof: C:/old proofs/案例/"manual".thy']])
def test_group_receives_reference_hints_without_reading_or_mutating_them(tmp_path, monkeypatch, hints):
    monkeypatch.setattr(controller_invocations, "invocation", invocation)
    state = {"target_files": {}, "problem_context": {"reference_case_hints": hints}}
    before = copy.deepcopy(state)
    context = SimpleNamespace(state=state, round_id="case-vc-proving-r1")
    group = {"id": "all", "report_directory": str(tmp_path / "report"),
             "directory": str(tmp_path / "copy"), "proof_manual": "manual.thy",
             "group_worker_lib": "helper.thy", "witnesses": [], "helpers": []}
    render_handoff(context, group)
    path = tmp_path / "report/group_worker_input.md"
    data = assignment(path)
    assert data["reference_case_hints"] == hints
    assert state == before
    assert not (tmp_path / "copy").exists()
    text = path.read_text(encoding="utf-8")
    assert "not accepted proofs or additional assumptions" in text
    assert "worker prechecks are optional" in text
    assert "main acceptance still runs the full current-group check" in text
    assert "match" in text.lower()
    commands = json.loads(text.split("```json\n")[2].split("\n```", 1)[0])
    assert [command["argv"][-1] for command in commands] == ["group-development", "group-check"]


@pytest.mark.parametrize("backend", ["isabelle", "rocq"])
def test_vc_reference_and_grouping_guidance_is_isabelle_only(tmp_path, monkeypatch, backend):
    paths = {key: tmp_path / (key + ".json")
             for key in ("input", "report", "output", "group_plan", "debug_manual")}
    monkeypatch.setattr(controller_rounds, "attempt_paths", lambda *_: paths)
    monkeypatch.setattr(controller_rounds, "_manual_obligations", lambda *_: [])
    monkeypatch.setattr(controller_rounds, "invocation", invocation)
    hints = ["Read-only prior proof package outside this workspace"]
    state = {"backend": backend, "target_files": {}, "backend_options": {},
             "main_root": str(tmp_path), "formal_case_lib_policy": "absent",
             "attempts": {}, "max_witnesses_per_group": 12,
             "problem_context": {"reference_case_hints": hints}}
    before = copy.deepcopy(state)
    task = {"phase": "vc-checking", "attempt_id": "case-vc-checking-r1", "source_annotation": "absent"}
    controller_rounds.render_handoff(state, task)
    data = assignment(paths["input"])
    text = paths["input"].read_text(encoding="utf-8")
    assert state == before
    if backend == "isabelle":
        assert data["reference_case_hints"] == hints
        assert "prefer one group within the configured limit" in text
    else:
        assert "reference_case_hints" not in data
        assert "prefer one group within the configured limit" not in text
    assert data["max_witnesses_per_group"] == 12
