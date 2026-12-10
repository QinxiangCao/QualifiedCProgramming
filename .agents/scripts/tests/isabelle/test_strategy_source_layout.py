"""Formal strategy destinations follow source ownership, not task version."""
import json
from pathlib import Path
import sys

import pytest

SCRIPTS = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(SCRIPTS/name) for name in ('verification-orchestrator', 'vc-proving')]
from path_utils import target_files_for_strategy
from isabelle_backend import strategies as strategies
from isabelle_backend.generation import publication_targets


@pytest.mark.parametrize('source,parent', [
    ('QCP_examples/verification/array2.strategies', 'Isabelle/Verification/Strategies/array2'),
    ('QCP_examples/verification/builtin/common.strategies', 'Isabelle/Verification/BuiltIn/Strategies/common'),
    ('QCP_examples/stdlib/string.strategies', 'Isabelle/stdlib/Strategies/string'),
    ('QCP_examples/Applications_human/fme/fme.strategies', 'Isabelle/examples/Applications_human/fme/Strategies/fme'),
    ('QCP_examples/QCP_demos_LLM/sll.strategies', 'Isabelle/examples/QCP_demos_LLM/Strategies/sll'),
])
def test_source_owner_mapping(source, parent):
    case = Path(source).stem
    first = target_files_for_strategy(source, case, 'a'*64)
    second = target_files_for_strategy(source, case, 'b'*64)
    assert first == second
    assert first['formal_directory'] == parent
    assert first['proof_manual_file'] == parent+'/'+case+'_strategy_proof.thy'


def test_historical_layout_remains_explicit():
    target = target_files_for_strategy('QCP_examples/demo/rules.strategies', 'rules', 'a'*64, layout='versioned-v1')
    assert target['formal_directory'] == 'Isabelle/examples/StrategyTasks/QCP_examples/demo/rules/'+'a'*16


def test_equal_stems_in_different_owners_are_independent():
    general = target_files_for_strategy('QCP_examples/verification/safeexec.strategies', 'safeexec')
    private = target_files_for_strategy('QCP_examples/Applications_human/convex_hull/safeexec.strategies', 'safeexec')
    assert general['formal_directory'] != private['formal_directory']


def test_layout_is_part_of_input_version(tmp_path, monkeypatch):
    source, config = tmp_path/'rules.strategies', tmp_path/'rules.tsv'
    source.write_text('rule', encoding='utf-8')
    config.write_text('interface_version\t1\n', encoding='utf-8')
    monkeypatch.setattr(strategies, 'parsed_strategy_sources', lambda *a, **k: [source])
    old, old_version = strategies.strategy_inputs(tmp_path, source, [], [], arch='32', endian='big', layout='versioned-v1')
    new, new_version = strategies.strategy_inputs(tmp_path, source, [], [], arch='32', endian='big')
    assert old['format'] == 3 and 'strategy_layout' not in old
    assert new['format'] == 5 and new['strategy_layout'] == strategies.STRATEGY_LAYOUT
    assert old_version != new_version


@pytest.mark.parametrize('source,case,version', [
    ('rules.strategies', 'rules', ''), ('QCP_examples/../rules.strategies', 'rules', ''),
    ('QCP_examples/demo/rules.strategies', 'other', ''),
    ('QCP_examples/demo/rules.strategies', 'rules', 'bad'),
])
def test_invalid_path_identity_rejected(source, case, version):
    with pytest.raises(ValueError):
        target_files_for_strategy(source, case, version)


def task(root, run_id='rules-new', version='b'*64):
    source=root/'QCP_examples/verification/rules.strategies'
    source.parent.mkdir(parents=True,exist_ok=True)
    if not source.exists():source.write_text('rule',encoding='utf-8')
    return dict(main_root=str(root), run_root=str(root/'verification_runs'/run_id), run_id=run_id,
        task_kind='strategy', phase='dependencies',
        target_files=target_files_for_strategy('QCP_examples/verification/rules.strategies','rules'),
        backend_options=dict(strategy_layout=strategies.STRATEGY_LAYOUT, strategy_version=version,
            input_mode='source-annotations', dependency_files=[], include=[], arch='32', endian='big', session='Rules'))


def test_publication_identity_is_part_of_transaction(tmp_path):
    state = task(tmp_path)
    assert publication_targets(state)['strategy_task_identity'].endswith('/STRATEGY_TASK.json')


def test_generated_candidate_records_owner_without_accepting_proof(tmp_path, monkeypatch):
    state = task(tmp_path)
    monkeypatch.setattr(strategies, 'run_tool', lambda *a, **k: {'status': 'passed'})
    output = tmp_path/'candidate'
    assert strategies.generate_strategy_candidate(state, output)['status'] == 'passed'
    assert json.loads((output/strategies.STRATEGY_PUBLICATION).read_text()) == strategies.strategy_publication_record(state)
    assert state['phase'] == 'dependencies'
    assert 'final_check' not in state


def test_failed_generation_does_not_record_owner(tmp_path, monkeypatch):
    state = task(tmp_path)
    monkeypatch.setattr(strategies, 'run_tool', lambda *a, **k: {'status': 'failed'})
    output = tmp_path/'candidate'
    assert strategies.generate_strategy_candidate(state, output)['status'] == 'failed'
    assert not (output/strategies.STRATEGY_PUBLICATION).exists()


def test_replaced_formal_version_is_not_reused(tmp_path, monkeypatch):
    state = task(tmp_path)
    monkeypatch.setattr(strategies, 'strategy_inputs', lambda *a, **k: ({}, 'b'*64))
    formal = tmp_path/state['target_files']['formal_directory']
    formal.mkdir(parents=True)
    marker = formal/strategies.STRATEGY_PUBLICATION
    assert strategies.strategy_input_errors(state)
    marker.write_text(json.dumps(strategies.strategy_publication_record(state)))
    assert not strategies.strategy_input_errors(state)
    record = strategies.strategy_publication_record(state)
    record['version'] = 'c'*64
    marker.write_text(json.dumps(record))
    assert strategies.strategy_input_errors(state)


def publication_fixture(tmp_path, monkeypatch):
    state = task(tmp_path)
    previous = task(tmp_path, 'rules-old', 'a'*64)
    previous['phase'] = 'done'
    formal = tmp_path/state['target_files']['formal_directory']
    formal.mkdir(parents=True)
    (formal/strategies.STRATEGY_PUBLICATION).write_text(json.dumps(strategies.strategy_publication_record(previous)))
    monkeypatch.setattr(strategies, '_load_state', lambda _: previous)
    output = tmp_path/'candidate'
    output.mkdir()
    expected = dict(goal_file=b'goal', goal_check_file=b'check', proof_manual_file=b'proved-body')
    for key in ('goal_file','goal_check_file'):
        (output/Path(state['target_files'][key]).name).write_bytes(expected[key])
    (output/Path(state['target_files']['proof_manual_file']).name).write_bytes(b'sorry-template')
    return state, previous, output, expected


def test_identical_contract_preserves_completed_proof(tmp_path, monkeypatch):
    state, previous, output, expected = publication_fixture(tmp_path, monkeypatch)
    strategies.preserve_strategy_proof(state, output, expected)
    assert (output/'rules_strategy_proof.thy').read_bytes() == b'proved-body'
    assert state['phase'] == 'dependencies'  # Preserving text never accepts a proof.


@pytest.mark.parametrize('change', ['goal', 'profile', 'unfinished', 'unmanaged'])
def test_changed_goal_or_owner_cannot_replace_existing_proof(tmp_path, monkeypatch, change):
    state, previous, output, expected = publication_fixture(tmp_path, monkeypatch)
    if change == 'goal':
        (output/'rules_strategy_goal.thy').write_bytes(b'changed-goal')
    elif change == 'profile':
        previous['backend_options']['arch'] = '64'
        formal = tmp_path/state['target_files']['formal_directory']
        (formal/strategies.STRATEGY_PUBLICATION).write_text(json.dumps(strategies.strategy_publication_record(previous)))
    elif change == 'unfinished':
        previous['phase'] = 'vc-proving'
    else:
        (tmp_path/state['target_files']['formal_directory']/strategies.STRATEGY_PUBLICATION).unlink()
    with pytest.raises(ValueError):
        strategies.preserve_strategy_proof(state, output, expected)
    assert expected['proof_manual_file'] == b'proved-body'
    if change == 'goal':
        assert (Path(state['run_root'])/'strategy-goal-review/rules_strategy_goal.thy').read_bytes() == b'changed-goal'
