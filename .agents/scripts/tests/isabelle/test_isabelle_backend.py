"""Backend identity and Isabelle source-edit ownership checks."""
import json
import sys
from pathlib import Path

import pytest

SCRIPTS = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(SCRIPTS / name) for name in ("verification-orchestrator", "vc-proving")]

from controller_cli import build_parser
from group_plan_utils import group_entries_from_plan
from isabelle_backend.tooling import edit_errors, library_surface, manual_index, source_parser
from path_utils import target_files_for_c
from spec_freeze import compare


def test_default_backend_and_independent_case_paths():
    args = build_parser().parse_args(["init-run", "--case", "case", "--target-c-file", "QCP_examples/demo/a.c"])
    assert args.backend == "rocq"
    rocq = target_files_for_c("QCP_examples/demo/a.c", "case")
    isa = target_files_for_c("QCP_examples/demo/a.c", "case", backend="isabelle")
    assert rocq["formal_case_lib"] == "Rocq/examples/demo/case_lib.v"
    assert isa["formal_case_lib"] == "Isabelle/examples/demo/case/case_lib.thy"
    assert len({Path(isa[k]).parent for k in ("formal_case_lib", "goal_file", "proof_auto_file", "proof_manual_file", "goal_check_file")}) == 1


def test_single_case_matching_source_directory_is_not_duplicated(tmp_path):
    source = tmp_path / "QCP_examples/demo/case/case.c"
    source.parent.mkdir(parents=True)
    source.write_text("int case(void) { return 0; }", encoding="utf-8")
    def paths(**kwargs):
        return target_files_for_c(source.relative_to(tmp_path), "case", main_root=tmp_path, **kwargs)
    assert paths(backend="isabelle")["formal_directory"] == "Isabelle/examples/demo/case"
    assert paths(backend="rocq")["formal_directory"] == "Rocq/examples/demo/case"
    assert paths(backend="isabelle", isabelle_case_subdirectory=True)["formal_directory"] == "Isabelle/examples/demo/case/case"
    (source.parent / "other.c").write_text("int other(void) { return 0; }", encoding="utf-8")
    assert paths(backend="isabelle")["formal_directory"] == "Isabelle/examples/demo/case/case"
    # Existing tasks validate their recorded choice, not today's sibling count.
    assert paths(backend="isabelle", isabelle_case_subdirectory=False)["formal_directory"] == "Isabelle/examples/demo/case"
    assert paths(backend="rocq")["formal_directory"] == "Rocq/examples/demo/case"


def test_single_case_nonmatching_source_directory_retains_case_subdirectory(tmp_path):
    source = tmp_path / "QCP_examples/demo/other/case.c"
    source.parent.mkdir(parents=True)
    source.write_text("int case(void) { return 0; }", encoding="utf-8")
    target = target_files_for_c(source.relative_to(tmp_path), "case", backend="isabelle", main_root=tmp_path)
    assert target["formal_directory"] == "Isabelle/examples/demo/other/case"


@pytest.mark.parametrize("body", [
    "by simp", "apply simp\ndone", "proof -\n  have h: True by simp\n  show True by (rule h)\nqed",
    "proof -\n  have h: True\n  proof -\n    show True by simp\n  qed\n  show True by (rule h)\nqed",
])
def test_proof_forms_and_nested_proofs(tmp_path, body):
    seed, candidate = tmp_path / "seed.thy", tmp_path / "candidate.thy"
    header = 'theory T imports Main begin\ncontext fixes x :: int begin\n'
    tail = '\nlemma proof_of_b: True sorry\nend\nend\n'
    seed.write_text(header + 'lemma proof_of_a: True sorry' + tail, encoding="utf-8")
    candidate.write_text(header + 'lemma proof_of_a: True ' + body + tail, encoding="utf-8")
    assert not edit_errors(seed, candidate, {"a"})
    assert [d["name"] for d in source_parser().declarations(candidate)] == ["proof_of_a", "proof_of_b"]


@pytest.mark.parametrize("change", ["statement", "context", "registration", "other", "sorry"])
def test_worker_cannot_change_contract_or_other_proof(tmp_path, change):
    seed, candidate = tmp_path / "seed.thy", tmp_path / "candidate.thy"
    original = 'theory T imports Main begin\ncontext fixes x :: int begin\nlemma proof_of_a [vc]: True sorry\nlemma proof_of_b: True sorry\nend\nend\n'
    value = original.replace('True sorry', 'True by simp', 1)
    if change == "statement": value = value.replace('[vc]: True', '[vc]: "x = x"')
    if change == "context": value = value.replace(':: int', ':: nat')
    if change == "registration": value = value.replace('[vc]', '[simp]')
    if change == "other": value = value.replace('proof_of_b: True sorry', 'proof_of_b: True by simp')
    if change == "sorry": value = original
    seed.write_text(original, encoding="utf-8")
    candidate.write_text(value, encoding="utf-8")
    assert edit_errors(seed, candidate, {"a"})


@pytest.mark.parametrize('unsupported_mode', ['direct', 'split'])
def test_manifest_roles_and_source_aligned_proof_plan(tmp_path, unsupported_mode):
    path = tmp_path / "case_proof_manual.thy"
    path.write_text('theory T imports Main begin\nlemma proof_of_v: True sorry\nend', encoding="utf-8")
    index = manual_index(path, rows=[["goal", "v", "primary-manual"], ["goal", "a", "primary-auto"]])
    plan = {"groups": [{"id": "one", "estimated_difficulty": 1, "witnesses": [{"name": "v", "proof_mode": "LLM_pre_process", "strategy": "simp"}]}]}
    assert group_entries_from_plan(index, plan)[0]["witnesses"][0]["name"] == "v"
    plan["groups"][0]["witnesses"][0]["proof_mode"] = unsupported_mode
    with pytest.raises(ValueError, match="proof_mode"):
        group_entries_from_plan(index, plan)


def test_frozen_library_keeps_existing_definitions_but_allows_new_lemmas():
    seed = 'theory L imports Main begin\ndefinition step :: "int => int" where "step x = x + 1"\nend'
    baseline = {"lib": library_surface(seed)}
    good = seed.removesuffix('end') + 'lemma helper: True by simp\nend'
    assert not compare(baseline, {"lib": library_surface(good)}, None)
    bad = good.replace('x + 1', 'x + 2')
    assert compare(baseline, {"lib": library_surface(bad)}, None)


def test_cartouches_and_comments_cannot_create_fake_declarations():
    text = 'theory T imports Main begin\n(* lemma fake: False sorry (* nested *) *)\nlemma a: "True"\nproof -\n text ‹lemma fake: False sorry›\n show True by simp\nqed\nend'
    assert [d["name"] for d in source_parser().text_declarations(text)] == ["a"]


def test_independent_group_helper_is_not_an_unchecked_case_library():
    from isabelle_backend.proving import helper_errors, helper_seed
    from types import SimpleNamespace
    context = SimpleNamespace(state={"target_files": {"goal_file": "case_goal.thy"}})
    group = {"helper_theory": "case_proof_lib", "helper_namespace": {"suffix": "__one"}}
    seed = helper_seed(group["helper_theory"], "case_goal")
    proved = seed.removesuffix('end\n') + 'lemma auxiliary__one: True by simp\nend\n'
    assert not helper_errors(context, group, proved, complete=True)
    for bad in (
        proved.replace('by simp', 'sorry'),
        proved.replace('lemma auxiliary__one: True by simp', 'axiomatization contradiction where bad: False'),
        proved.replace('auxiliary__one', 'auxiliary__other'),
        proved.replace('begin', 'begin\nlocale extra = assumes contradiction: False'),
        proved.replace('imports case_goal', 'imports case_goal case_proof_auto'),
    ):
        assert helper_errors(context, group, bad, complete=True)


def test_groups_merge_into_one_stable_proof_library():
    from isabelle_backend.proving import combine_helpers, helper_errors, helper_seed, add_imports
    from types import SimpleNamespace
    seed = helper_seed("case_proof_lib", "case_goal")
    first = seed.removesuffix("end\n") + "lemma first__one: True by simp\nend\n"
    second = seed.removesuffix("end\n") + "lemma second__two: True by simp\nend\n"
    merged = combine_helpers(seed, [first, second])
    assert [d["name"] for d in source_parser().text_declarations(merged)] == ["first__one", "second__two"]
    assert merged.count("theory case_proof_lib") == 1
    with pytest.raises(ValueError, match="conflicting"):
        combine_helpers(seed, [first, first])
    context = SimpleNamespace(files={"case_proof_lib.thy": merged.encode()}, state={"target_files": {"goal_file": "case_goal.thy"}})
    group = {"helper_theory": "case_proof_lib", "helper_namespace": {"suffix": "__three"}}
    appended = merged.removesuffix("end\n") + "lemma third__three: True by simp\nend\n"
    assert not helper_errors(context, group, appended, complete=True)
    assert helper_errors(context, group, appended.replace("first__one: True", "first__one: False"), complete=True)
    manual = "theory M imports case_goal case_proof_lib begin\nend"
    assert add_imports(manual, ["case_proof_lib"]) == manual


def test_two_group_candidates_publish_one_proof_library(tmp_path):
    from isabelle_backend.proving import IsabelleProvingContext, helper_seed, merge, seed_manual
    manual = 'theory case_proof_manual imports Main begin\nlemma proof_of_a: True sorry\nlemma proof_of_b: True sorry\nend\n'
    reports = tmp_path / "reports"
    reports.mkdir()
    context = IsabelleProvingContext(
        state={"target_files": {"goal_file": "case_goal.thy"}}, main_root=tmp_path,
        run_root=tmp_path, round_id="round", directory=tmp_path / "round",
        report_directory=reports, proof_manual=Path("case_proof_manual.thy"),
        formal_case_lib=Path("case_lib.thy"), groups=[],
        files={"case_proof_manual.thy": manual.encode()}, library=None)
    for group_id, witness in (("one", "a"), ("two", "b")):
        directory, report = tmp_path / group_id, reports / group_id
        directory.mkdir()
        report.mkdir()
        group = dict(id=group_id, directory=str(directory), report_directory=str(report),
            proof_manual=str(directory / "case_proof_manual.thy"),
            group_worker_lib=str(directory / "case_proof_lib.thy"),
            helper_theory="case_proof_lib", helper_namespace={"suffix": "__" + group_id},
            witnesses=[{"name": witness, "split_goals": []}])
        context.groups.append(group)
        Path(group["proof_manual"]).write_text(seed_manual(context, group).replace(
            f"proof_of_{witness}: True sorry", f"proof_of_{witness}: True by simp"), encoding="utf-8")
        helper = helper_seed("case_proof_lib", "case_goal").removesuffix("end\n")
        Path(group["group_worker_lib"]).write_text(helper + f"lemma aux__{group_id}: True by simp\nend\n", encoding="utf-8")
        (report / "group_worker_report.json").write_text('{"status":"completed"}', encoding="utf-8")
    result = merge(context)
    assert result["status"] == "passed", result
    assert result["candidate"]["helpers"] == ["case_proof_lib.thy"]
    output = Path(result["directory"])
    assert [p.name for p in output.glob("*proof_lib*.thy")] == ["case_proof_lib.thy"]
    merged = (output / "case_proof_manual.thy").read_text(encoding="utf-8")
    assert merged.count("case_proof_lib") == 1 and "sorry" not in merged
    assert [d["name"] for d in source_parser().text_declarations(
        (output / "case_proof_lib.thy").read_text(encoding="utf-8"))] == ["aux__one", "aux__two"]


@pytest.mark.parametrize("suffix", ["1", "spatial"])
def test_generated_split_goal_parent_names(tmp_path, suffix):
    path = tmp_path / "case_proof_manual.thy"
    path.write_text(f'theory T imports Main begin\nlemma proof_of_v_split_goal_{suffix}: True sorry\nlemma proof_of_v: True sorry\nend', encoding="utf-8")
    index = manual_index(path, rows=[["goal", "v", "primary-manual"], ["goal", "v_split_goal_" + suffix, "split"]])
    assert index["split_goals"]["v"] == ["v_split_goal_" + suffix]
    assert index["by_name"]["v_split_goal_" + suffix]["parent"] == "v"


def test_split_goal_cannot_be_attached_to_unknown_parent(tmp_path):
    path = tmp_path / "case_proof_manual.thy"
    path.write_text('theory T imports Main begin\nlemma proof_of_v: True sorry\nlemma proof_of_other_split_goal_spatial: True sorry\nend', encoding="utf-8")
    with pytest.raises(ValueError, match="primary parent"):
        manual_index(path, rows=[["goal", "v", "primary-manual"], ["goal", "other_split_goal_spatial", "split"]])


def test_strategy_task_version_reuse_and_invalidation(tmp_path, capsys, monkeypatch):
    import argparse
    from contextlib import nullcontext
    from isabelle_backend import strategies as controller_strategies
    monkeypatch.setattr(controller_strategies, "strategy_registry_lock", lambda *_: nullcontext())
    from controller_state import _load_state
    source = tmp_path / "QCP_examples/verification/rules.strategies"
    source.parent.mkdir(parents=True)
    config = tmp_path / "rules.tsv"
    source.write_text('id : 1\n', encoding='utf-8')
    monkeypatch.setattr(controller_strategies, 'parsed_strategy_sources', lambda *a, **k: [source])
    config.write_text('interface_version\t1\n', encoding='utf-8')
    args = argparse.Namespace(main_root=str(tmp_path), case='rules', strategy_source='QCP_examples/verification/rules.strategies',
        isabelle_config='rules.tsv', isabelle_session='Rules', isabelle_command_json='["isabelle"]',
        dependency_file=[], include=[], timestamp='20261026000000', max_witnesses_per_group=12,
        max_parallel_group_workers=2, arch='32', endian='big')
    assert controller_strategies.init_strategy_run(args) == 0
    first = json.loads(capsys.readouterr().out)
    state = _load_state(Path(first['run_root']))
    assert state['task_kind'] == 'strategy'
    assert state['current']['annotation'] is None
    assert 'proof_auto_file' not in state['target_files']
    assert controller_strategies.init_strategy_run(args) == 0
    again = json.loads(capsys.readouterr().out)
    assert again['run_id'] == first['run_id'] and again['reused']
    source.write_text('id : 2\n', encoding='utf-8')
    assert controller_strategies.strategy_input_errors(state)
    with pytest.raises(ValueError, match='unfinished task'):
        controller_strategies.init_strategy_run(args)
    state['phase'] = 'done'
    from controller_state import _save_state
    _save_state(Path(first['run_root']), state)
    assert controller_strategies.init_strategy_run(args) == 0
    changed = json.loads(capsys.readouterr().out)
    assert changed['run_id'] != first['run_id']


def test_annotation_sources_have_independent_identity(tmp_path):
    from spec_freeze import isabelle_annotation_entries
    a,b=tmp_path/'a.h',tmp_path/'b.h'
    a.write_text('/*@ Printing Isabelle Name f := A.f */',encoding='utf-8')
    b.write_text('/*@ Printing Isabelle Name f := B.f */',encoding='utf-8')
    assert isabelle_annotation_entries(a)=={'name:f':'A.f'}
    assert isabelle_annotation_entries(b)=={'name:f':'B.f'}


@pytest.mark.parametrize('replacement',['','/*@ Import Isabelle imports C */'])
def test_frozen_header_import_cannot_be_removed_or_replaced(tmp_path,replacement):
    from spec_freeze import isabelle_annotation_entries,spec_freeze_findings,extract_spec_surface
    c,h=tmp_path/'case.c',tmp_path/'header.h'
    c.write_text('int f(void) {return 0;}',encoding='utf-8')
    h.write_text('/*@ Import Isabelle imports A */\n/*@ Import Isabelle imports B */',encoding='utf-8')
    record={'baseline':extract_spec_surface(c,None),'functions':['f'],
            'isabelle_annotations':{str(h):isabelle_annotation_entries(h)}}
    assert not spec_freeze_findings(record,c_file=c,lib_file=None)
    h.write_text('/*@ Import Isabelle imports A */\n'+replacement,encoding='utf-8')
    assert any(item['entry'].endswith('Import Isabelle imports B') for item in spec_freeze_findings(record,c_file=c,lib_file=None))


def test_conflicting_name_annotation_is_rejected(tmp_path):
    from spec_freeze import isabelle_annotation_entries
    source=tmp_path/'header.h'
    source.write_text('/*@ Printing Isabelle Name f := A.f */\n/*@ Printing Isabelle Name f := B.f */',encoding='utf-8')
    with pytest.raises(ValueError,match='conflicting Isabelle annotation'):isabelle_annotation_entries(source)


def test_import_order_is_frozen_without_mutating_saved_record(tmp_path):
    from copy import deepcopy
    from spec_freeze import isabelle_annotation_entries,spec_freeze_findings,extract_spec_surface
    source=tmp_path/'case.c'
    original='/*@ Import Isabelle imports A */\n/*@ Import Isabelle imports B */\n'
    source.write_text(original,encoding='utf-8')
    record={'baseline':extract_spec_surface(source,None),'functions':[],
            'isabelle_annotations':{str(source):isabelle_annotation_entries(source)}}
    saved=deepcopy(record)
    assert not spec_freeze_findings(record,c_file=source,lib_file=None)
    source.write_text('/*@ Import Isabelle imports B */\n/*@ Import Isabelle imports A */',encoding='utf-8')
    assert any(item['entry'].endswith('@commands') for item in spec_freeze_findings(record,c_file=source,lib_file=None))
    assert record==saved


def test_frozen_name_mapping_cannot_silently_change(tmp_path):
    from spec_freeze import isabelle_annotation_entries,spec_freeze_findings,extract_spec_surface
    source=tmp_path/'case.c'
    source.write_text('/*@ Printing Isabelle Name step := L.step */\nint f(void) {return 0;}',encoding='utf-8')
    record={'baseline':extract_spec_surface(source,None),'functions':['f'],
            'isabelle_annotations':{str(source):isabelle_annotation_entries(source)}}
    assert not spec_freeze_findings(record,c_file=source,lib_file=None)
    source.write_text(source.read_text(encoding='utf-8').replace('L.step','Other.step'),encoding='utf-8')
    assert any(item['entry'].endswith('name:step') for item in spec_freeze_findings(record,c_file=source,lib_file=None))
