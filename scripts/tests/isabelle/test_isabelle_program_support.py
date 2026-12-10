"""Local immutable library imports use the Isabelle generation boundary."""
from pathlib import Path
import json
import sys

import pytest

ROOT = Path(__file__).resolve().parents[3]
SCRIPTS = ROOT / ".agents/scripts"
sys.path[:0] = [str(SCRIPTS / name) for name in
               ("verification-orchestrator", "vc-proving", "common")]
from isabelle_backend import generation as backend
import symexec_tooling


def make_state(root, imports="A"):
    folder = root / "case"
    folder.mkdir()
    (folder / "case_lib.thy").write_text(
        "theory case_lib imports " + imports + " begin end", encoding="utf-8")
    (root / "config.tsv").write_text("interface_version\t1\n", encoding="utf-8")
    (root / "QCP_examples/demo").mkdir(parents=True)
    (root / "QCP_examples/demo/case.c").write_text("int f(void) {return 0;}", encoding="utf-8")
    return {"main_root": str(root), "case": "case", "task_kind": "program",
            "target_files": {"formal_case_lib": "case/case_lib.thy", "formal_directory": "case",
                             "c_file": "QCP_examples/demo/case.c", "goal_file": "case/case_goal.thy",
                             "proof_auto_file": "case/case_proof_auto.thy",
                             "proof_manual_file": "case/case_proof_manual.thy",
                             "goal_check_file": "case/case_goal_check.thy"},
            "backend_options": {"config_file": "config.tsv", "session": "Case"}}


def theory(root, name, imports="Main", body=""):
    path = root / "case" / (name + ".thy")
    path.write_text(f"theory {name} imports {imports} begin\n{body}\nend\n", encoding="utf-8")
    return path


@pytest.mark.parametrize('source_import', [True, False])
def test_shared_session_is_frozen_without_becoming_a_published_copy(tmp_path,monkeypatch,source_import):
    state=make_state(tmp_path,'"SharedLibrary.Shared"')
    base=tmp_path/'Isabelle/shared';base.mkdir(parents=True)
    (base/'ROOT').write_text('session SharedLibrary = HOL +\n theories Shared\n')
    library=base/'Shared.thy';library.write_text('theory Shared imports Main begin end')
    if source_import:
        (tmp_path/'QCP_examples/demo/case.c').write_text('/*@ Import Isabelle imports SharedLibrary.Shared */\nint f(void){return 0;}')
    assert backend.program_support_files(state)==[library]
    assert backend.program_support_files(state,local_only=True)==[]
    assert 'library_support_inputs' not in backend.publication_targets(state)
    output=tmp_path/'generated';output.mkdir()
    def run(*args,**kwargs):
        assert not (output/'Shared.thy').exists()
        return {'status':'passed'}
    monkeypatch.setattr(backend,'run_tool',run)
    assert backend.generate_candidate(state,output)['status']=='passed'
    assert not (output/backend.LIBRARY_SUPPORT_RECEIPT).exists()
    def changed(*args,**kwargs):
        library.write_text('theory Shared imports Main begin\nlemma edited: True by simp\nend')
        return {'status':'passed'}
    monkeypatch.setattr(backend,'run_tool',changed)
    assert backend.generate_candidate(state,output)['status']=='failed'


def test_transitive_local_imports_and_qualified_parents(tmp_path):
    state = make_state(tmp_path, 'A "Registered.Parent"')
    a = theory(tmp_path, "A", "B")
    b = theory(tmp_path, "B")
    unrelated = theory(tmp_path, "Unrelated")
    assert backend.program_support_files(state) == [b, a]
    assert unrelated not in backend.program_support_files(state)
    assert backend.publication_targets(state)["library_support_inputs"] == "case/LIBRARY_SUPPORT_INPUTS.json"


def test_no_support_keeps_existing_publication_layout(tmp_path):
    state = make_state(tmp_path, '"Registered.Parent"')
    assert backend.program_support_files(state) == []
    assert "library_support_inputs" not in backend.publication_targets(state)


@pytest.mark.parametrize("has_case_library", [True, False])
def test_header_import_is_staged_and_published_without_case_library_dependency(
        tmp_path, monkeypatch, has_case_library):
    state = make_state(tmp_path, '"Registered.Parent"')
    if not has_case_library:
        (tmp_path / "case/case_lib.thy").unlink()
    shared = tmp_path / "Isabelle/Shared"
    shared.mkdir(parents=True)
    child = shared / "Child.thy"
    child.write_text('theory Child imports "Registered.Parent" begin end', encoding="utf-8")
    library = shared / "Shared.thy"
    library.write_text('theory Shared imports Child begin end', encoding="utf-8")
    (tmp_path / "QCP_examples/demo/case.c").write_text('#include "case.h"\n', encoding="utf-8")
    (tmp_path / "QCP_examples/demo/case.h").write_text(
        '/*@ Import Isabelle imports Shared */\n', encoding="utf-8")
    prepare_generator(monkeypatch)
    assert backend.program_support_files(state) == [child, library]
    from isabelle_backend.history import history_targets
    archived = history_targets(state)
    assert all(name in archived for name in
               ("Isabelle/Shared/Child.thy", "Isabelle/Shared/Shared.thy", "case/Child.thy", "case/Shared.thy"))
    targets = backend.publication_targets(state)
    assert targets["library_support_0"] == "case/Child.thy"
    assert targets["library_support_1"] == "case/Shared.thy"
    output = tmp_path / "candidate"
    output.mkdir()
    def run(*args, **kwargs):
        assert (output / "Child.thy").read_bytes() == child.read_bytes()
        assert (output / "Shared.thy").read_bytes() == library.read_bytes()
        return {"status": "passed"}
    monkeypatch.setattr(backend, "run_tool", run)
    assert backend.generate_candidate(state, output)["status"] == "passed"
    receipt = json.loads((output / backend.LIBRARY_SUPPORT_RECEIPT).read_text())
    assert [r["source"] for r in receipt] == ["Isabelle/Shared/Child.thy", "Isabelle/Shared/Shared.thy"]
    for source in (child, library):
        (tmp_path / "case" / source.name).write_bytes(source.read_bytes())
    (tmp_path / "case" / backend.LIBRARY_SUPPORT_RECEIPT).write_text(
        json.dumps(receipt), encoding="utf-8")
    assert backend.program_support_files(state) == [child, library]


def test_header_cannot_import_generated_proof(tmp_path, monkeypatch):
    state = make_state(tmp_path, '"Registered.Parent"')
    (tmp_path / "QCP_examples/demo/case.c").write_text(
        '/*@ Import Isabelle imports other_proof_manual */', encoding="utf-8")
    prepare_generator(monkeypatch)
    with pytest.raises(ValueError, match="generated proof or contract"):
        backend.program_support_files(state)


@pytest.mark.parametrize("bad", ["case_goal", "case_proof_manual", "other_goal",
                                "other_strategy_proof", "other_proof_lib"])
def test_generated_imports_are_rejected_transitively(tmp_path, bad):
    state = make_state(tmp_path)
    theory(tmp_path, "A", bad)
    with pytest.raises(ValueError, match="generated proof or contract"):
        backend.program_support_files(state)


def test_cycle_is_rejected(tmp_path):
    state = make_state(tmp_path)
    theory(tmp_path, "A", "B")
    theory(tmp_path, "B", "A")
    with pytest.raises(ValueError, match="cyclic"):
        backend.program_support_files(state)


def test_escape_import_is_not_followed(tmp_path):
    state = make_state(tmp_path, '"../outside"')
    with pytest.raises(ValueError, match="same-directory"):
        backend.program_support_files(state)


def test_name_mismatch_is_rejected(tmp_path):
    state = make_state(tmp_path)
    theory(tmp_path, "A").write_text("theory Different imports Main begin end", encoding="utf-8")
    with pytest.raises(ValueError, match="filename"):
        backend.program_support_files(state)


@pytest.mark.parametrize("body", ["axiomatization where false_axiom: False",
                                "lemma false_lemma: False sorry", "ML \\<open>val x=1\\<close>"])
def test_support_uses_existing_case_library_safety_policy(tmp_path, body):
    state = make_state(tmp_path)
    theory(tmp_path, "A", body=body)
    with pytest.raises(ValueError, match="unsafe local library support"):
        backend.program_support_files(state)


def prepare_generator(monkeypatch):
    monkeypatch.setattr(symexec_tooling, "_symexec_search_paths", lambda *args: ([], []))
    monkeypatch.setattr(symexec_tooling, "_extra_symexec_flags", lambda *args: [])


def test_support_is_staged_before_native_and_recorded(tmp_path, monkeypatch):
    state = make_state(tmp_path)
    support = theory(tmp_path, "A")
    original = support.read_bytes()
    output = tmp_path / "candidate"
    output.mkdir()
    prepare_generator(monkeypatch)
    def run(*args, **kwargs):
        assert (output / "A.thy").read_bytes() == original
        assert (output / backend.LIBRARY_SUPPORT_RECEIPT).is_file()
        return {"status": "passed"}
    monkeypatch.setattr(backend, "run_tool", run)
    result = backend.generate_candidate(state, output)
    assert result["status"] == "passed"
    receipt = json.loads((output / backend.LIBRARY_SUPPORT_RECEIPT).read_text())
    assert receipt == [{"source": "case/A.thy", "copy": "A.thy", "sha256": backend.fingerprint(support)}]
    assert support.read_bytes() == original


def test_source_edit_during_generation_is_rejected(tmp_path, monkeypatch):
    state = make_state(tmp_path)
    support = theory(tmp_path, "A")
    output = tmp_path / "candidate"
    output.mkdir()
    prepare_generator(monkeypatch)
    def run(*args, **kwargs):
        support.write_text('theory A imports Main begin definition v where "v = True" end', encoding="utf-8")
        return {"status": "passed"}
    monkeypatch.setattr(backend, "run_tool", run)
    assert backend.generate_candidate(state, output)["status"] == "failed"


def test_staged_support_is_not_silently_overwritten(tmp_path, monkeypatch):
    state = make_state(tmp_path)
    theory(tmp_path, "A")
    output = tmp_path / "candidate"
    output.mkdir()
    (output / "A.thy").write_text("different", encoding="utf-8")
    prepare_generator(monkeypatch)
    with pytest.raises(ValueError, match="preserving different"):
        backend.generate_candidate(state, output)
    assert (output / "A.thy").read_text() == "different"
