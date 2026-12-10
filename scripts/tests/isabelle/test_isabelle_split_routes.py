"""Safety checks for choosing primary proofs without unused split drafts."""
from pathlib import Path
import sys
from types import SimpleNamespace

import pytest

ROOT = Path(__file__).resolve().parents[3]
sys.path[:0] = [str(ROOT / '.agents/scripts/vc-proving'),
               str(ROOT / 'Isabelle/CPredInterface/tools')]
from proof_manifest import omit_unused_split_drafts, text_declarations
from group_plan_utils import group_entries_from_plan, group_check_names
from isabelle_backend.proving import proof_route_seed
from isabelle_backend.tooling import manual_index


def route_context(text, rows):
    return SimpleNamespace(proof_manual=Path('case_proof_manual.thy'), groups=[], files={
        'case_proof_manual.thy': text.encode(), 'ISABELLE_GOALS.tsv': rows.encode()})


def test_manifest_roles_not_name_fragments_select_optional_drafts():
    text = ('theory T imports Main begin\n'
            'lemma proof_of_primary_split_goal_1: True sorry\n'
            'lemma proof_of_v_split_goal_1: False sorry\nend')
    rows = ('goal\tprimary_split_goal_1\tprimary-manual\n'
            'goal\tv_split_goal_1\tsplit\n')
    context = route_context(text, rows)
    direct = proof_route_seed(context, set())
    assert 'proof_of_primary_split_goal_1' in direct
    assert 'proof_of_v_split_goal_1' not in direct
    assert proof_route_seed(context, {'v_split_goal_1'}) == text
    with pytest.raises(ValueError, match='unregistered split'):
        proof_route_seed(context, {'primary_split_goal_1'})


def test_missing_selected_draft_does_not_create_placeholder():
    context = route_context('theory T imports Main begin end', 'goal\tv_split_goal_1\tsplit\n')
    with pytest.raises(ValueError, match='no placeholder was created'):
        proof_route_seed(context, {'v_split_goal_1'})


def test_optional_split_absence_never_makes_primary_optional(tmp_path):
    path = tmp_path / 'case_proof_manual.thy'
    path.write_text('theory T imports Main begin\nlemma proof_of_v: True by simp\nend')
    rows = [['goal', 'v', 'primary-manual'], ['goal', 'v_split_goal_1', 'split']]
    index = manual_index(path, rows=rows)
    assert index['by_name']['v_split_goal_1']['declaration_present'] is False
    path.write_text('theory T imports Main begin end')
    with pytest.raises(ValueError, match='primary-manual'):
        manual_index(path, rows=rows)


@pytest.mark.parametrize('mode', ['LLM_pre_process', 'aggressive_pre_process'])
def test_preparation_and_merge_keep_only_required_drafts(tmp_path, mode):
    from isabelle_backend.proving import IsabelleProvingContext, helper_seed, merge, seed_manual
    reports = tmp_path / 'reports'
    reports.mkdir()
    directory = tmp_path / 'group'
    directory.mkdir()
    manual = ('theory case_proof_manual imports Main begin\n'
              'lemma proof_of_v_split_goal_1: True sorry\n'
              'lemma proof_of_v: True sorry\nend\n')
    group = dict(id='one', directory=str(directory), report_directory=str(reports),
        proof_manual=str(directory / 'case_proof_manual.thy'),
        group_worker_lib=str(directory / 'case_proof_lib.thy'),
        helper_theory='case_proof_lib', helper_namespace={'suffix': '__one'},
        witnesses=[{'name': 'v', 'proof_mode': mode,
                    'split_goals': [{'name': 'v_split_goal_1'}]}])
    rows = 'goal\tv\tprimary-manual\ngoal\tv_split_goal_1\tsplit\n'
    context = IsabelleProvingContext(state={'target_files': {'goal_file': 'case_goal.thy'}},
        main_root=tmp_path, run_root=tmp_path, round_id='round', directory=tmp_path / 'round',
        report_directory=reports, proof_manual=Path('case_proof_manual.thy'),
        formal_case_lib=Path('case_lib.thy'), groups=[group],
        files={'case_proof_manual.thy': manual.encode(), 'ISABELLE_GOALS.tsv': rows.encode()}, library=None)
    (directory / 'ISABELLE_GOALS.tsv').write_bytes(rows.encode())
    seed = seed_manual(context, group)
    assert ('proof_of_v_split_goal_1' in seed) == (mode == 'aggressive_pre_process')
    Path(group['proof_manual']).write_text(seed.replace('sorry', 'by simp'))
    Path(group['group_worker_lib']).write_text(helper_seed('case_proof_lib', 'case_goal'))
    (reports / 'group_worker_report.json').write_text('{"status":"completed"}')
    result = merge(context)
    assert result['status'] == 'passed', result
    merged = (Path(result['directory']) / 'case_proof_manual.thy').read_text()
    assert 'sorry' not in merged and 'proof_of_v:' in merged
    assert ('proof_of_v_split_goal_1' in merged) == (mode == 'aggressive_pre_process')


def test_omitting_a_draft_does_not_change_primary_or_goal_definition():
    text = ('theory P imports Main begin\n'
            'lemma proof_of_v_split_goal_1: "vc.v_split_goal_1" sorry\n'
            'lemma proof_of_v [proofs]: "vc.v" by simp\nend\n')
    result = omit_unused_split_drafts(text, {'v_split_goal_1'})
    assert [d['name'] for d in text_declarations(result)] == ['proof_of_v']
    assert 'lemma proof_of_v [proofs]: "vc.v" by simp' in result
    assert 'sorry' not in result and 'oops' not in result


@pytest.mark.parametrize('body', ['by simp', 'proof -\n show ?thesis by simp\nqed'])
def test_completed_split_is_never_removed(body):
    text = 'theory P imports Main begin\nlemma proof_of_v_split_goal_1: True ' + body + '\nend'
    assert omit_unused_split_drafts(text, {'v_split_goal_1'}) == text


def test_unselected_and_selected_routes_have_different_check_sets():
    index = {'backend': 'isabelle', 'top_level': ['v'],
             'by_name': {'v': {}, 'v_split_goal_1': {}},
             'split_goals': {'v': ['v_split_goal_1']}}
    direct = {'groups': [{'id': 'one', 'estimated_difficulty': 1,
        'witnesses': [{'name': 'v', 'proof_mode': 'LLM_pre_process', 'strategy': 'Use original branch'}]}]}
    split = {'groups': [{'id': 'one', 'estimated_difficulty': 1,
        'witnesses': [{'name': 'v', 'proof_mode': 'aggressive_pre_process',
            'split_strategies': {'v_split_goal_1': 'Prove selected split'}}]}]}
    assert group_check_names(group_entries_from_plan(index, direct)[0]) == ['v']
    assert group_check_names(group_entries_from_plan(index, split)[0]) == ['v', 'v_split_goal_1']
    split['groups'][0]['witnesses'][0]['split_strategies'] = {}
    with pytest.raises(ValueError):
        group_entries_from_plan(index, split)


def test_a_draft_omission_never_creates_a_fact_or_a_proof():
    original = 'theory P imports Main begin\nlemma proof_of_v_split_goal_1: False sorry\nend'
    result = omit_unused_split_drafts(original, {'v_split_goal_1'})
    assert not text_declarations(result)
    assert result == 'theory P imports Main begin\n\nend'
