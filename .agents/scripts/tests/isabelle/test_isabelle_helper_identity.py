"""Proof helpers remain stable and distinct across program/strategy ancestors."""
import json
from pathlib import Path
import sys

import pytest

SCRIPTS = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(SCRIPTS / name) for name in ("verification-orchestrator", "vc-proving")]
from isabelle_backend.proving import new_helper_theory, task_helper_theory


def test_role_names_and_existing_tasks():
    assert new_helper_theory({"case": "c", "task_kind": "strategy"}) == "c_strategy_proof_lib"
    assert new_helper_theory({"case": "c"}) == "c_proof_lib"
    assert task_helper_theory({"case": "c", "task_kind": "strategy"}, {}) == "c_proof_lib"
    assert task_helper_theory({"case": "c"}, {"helper_theory": "c_program_proof_lib"}) == "c_program_proof_lib"
    with pytest.raises(ValueError):
        task_helper_theory({"case": "c"}, {"helper_theory": "../foreign"})


@pytest.mark.parametrize("helper,expected", [(None, "c_program_proof_lib"),
                                           ("c_strategy_proof_lib", "c_proof_lib")])
def test_imported_strategy_helper_collision(tmp_path, helper, expected):
    task = {"phase": "vc-proving"}
    if helper:
        task["helper_theory"] = helper
    path = tmp_path / "reports" / "strategy-run" / "controller_state.json"
    path.parent.mkdir(parents=True)
    path.write_text(json.dumps({"case": "c", "attempts": {"proof": task}}), encoding="utf-8")
    state = {"case": "c", "main_root": str(tmp_path),
             "strategy_dependencies": [{"run_id": "strategy-run"}]}
    assert new_helper_theory(state) == expected
    frozen = {"helper_theory": expected}
    path.unlink()
    assert task_helper_theory(state, frozen) == expected
