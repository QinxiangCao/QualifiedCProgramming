"""Completed strategy identities are bound to report archives and current bytes."""
import json
from pathlib import Path
import sys

import pytest

ROOT = Path(__file__).resolve().parents[3]
sys.path[:0] = [str(ROOT / 'Isabelle/CPredInterface/tools'),
                str(ROOT / '.agents/scripts/verification-orchestrator'),
                str(ROOT / '.agents/scripts/vc-proving')]
from package_paths import strategy_task_record, strategy_publication_index
from package_replay import snapshot
from isabelle_backend.metadata_cleanup import NAMES, cleanup, recover
from isabelle_backend import strategies


def package(tmp_path):
    directory = tmp_path / 'Isabelle/examples/Strategies/rules'
    directory.mkdir(parents=True)
    (directory/'ROOT').write_text('session Strategy_rules = HOL + theories rules_strategy_goal')
    (directory/'rules_strategy_goal.thy').write_text('theory rules_strategy_goal imports Main begin end')
    report = tmp_path/'reports/run'
    report.mkdir(parents=True)
    state = dict(main_root=str(tmp_path), report_root=str(report), run_root=str(tmp_path/'verification_runs/run'),
                 run_id='run', phase='done', backend='isabelle', task_kind='strategy', generation=1,
                 target_files=dict(formal_directory=directory.relative_to(tmp_path).as_posix(),
                                   source_file='QCP_examples/rules.strategies'),
                 backend_options=dict(strategy_version='v', strategy_layout='source-tree-v1',
                                      arch='32', endian='big', session='Strategy_rules'))
    identity = strategies.strategy_publication_record(state)
    (directory/'STRATEGY_TASK.json').write_text(json.dumps(identity))
    for name in NAMES:
        (directory/name).write_text(name)
    (report/'controller_state.json').write_text(json.dumps(state))
    return directory, report, state, identity


def completed(tmp_path):
    directory, report, state, identity = package(tmp_path)
    removed = cleanup(state, snapshot(directory), {'status':'passed'})
    assert 'STRATEGY_TASK.json' in removed
    assert not (directory/'STRATEGY_TASK.json').exists()
    return directory, report, state, identity


def test_completion_archive_supplies_identity_without_formal_json(tmp_path):
    directory, report, state, identity = completed(tmp_path)
    assert strategy_task_record(tmp_path, directory) == identity
    assert cleanup(state, snapshot(directory), {'status':'passed'}) == []
    recover(state, force=True)
    assert json.loads((directory/'STRATEGY_TASK.json').read_text()) == identity


@pytest.mark.parametrize('change', ['proof', 'archive', 'profile', 'unfinished'])
def test_changed_package_or_archive_is_rejected(tmp_path, change):
    directory, report, state, identity = completed(tmp_path)
    if change == 'proof':
        (directory/'rules_strategy_goal.thy').write_text('changed')
    elif change == 'archive':
        path = report/'final-check/generated-metadata/STRATEGY_TASK.json'
        path.write_text(json.dumps(dict(identity, version='wrong')))
    elif change == 'profile':
        state['backend_options']['arch'] = '64'
        (report/'controller_state.json').write_text(json.dumps(state))
    else:
        state['phase'] = 'vc-proving'
        (report/'controller_state.json').write_text(json.dumps(state))
    with pytest.raises(ValueError):
        strategy_task_record(tmp_path, directory)


def test_separately_archived_publication_preserves_completed_identity(tmp_path):
    directory, report, state, identity = completed(tmp_path)
    (report/'final-check/generated-metadata/STRATEGY_TASK.json').unlink()
    strategy_publication_index(tmp_path, directory).unlink()
    (report/'strategy-publication.json').write_text(json.dumps(
        dict(format=1, run_id=state['run_id'], identity=identity, package=snapshot(directory))))
    assert strategy_task_record(tmp_path, directory) == identity


def test_ambiguous_report_owners_are_rejected(tmp_path):
    directory, report, state, identity = completed(tmp_path)
    second = tmp_path/'reports/other'
    second.mkdir()
    state = dict(state, run_id='other', report_root=str(second))
    other = dict(identity, run_id='other')
    (second/'controller_state.json').write_text(json.dumps(state))
    (second/'strategy-publication.json').write_text(json.dumps(
        dict(format=1, run_id='other', identity=other, package=snapshot(directory))))
    strategy_publication_index(tmp_path, directory).unlink()
    with pytest.raises(ValueError, match='ambiguous'):
        strategy_task_record(tmp_path, directory)


def test_registered_publication_selects_owner_when_proof_bytes_are_reused(tmp_path):
    directory, report, state, identity = completed(tmp_path)
    second = tmp_path/'reports/next-run'
    second.mkdir()
    state = dict(state, run_id='next-run', report_root=str(second))
    identity = dict(identity, run_id='next-run')
    (second/'controller_state.json').write_text(json.dumps(state))
    (directory/'STRATEGY_TASK.json').write_text(json.dumps(identity))
    for name in NAMES:
        (directory/name).write_text(name)
    cleanup(state, snapshot(directory), {'status':'passed'})
    assert strategy_task_record(tmp_path, directory) == identity


def test_unrelated_report_does_not_claim_package(tmp_path):
    directory, report, state, identity = completed(tmp_path)
    unrelated = tmp_path/'other'
    unrelated.mkdir()
    assert strategy_task_record(tmp_path, unrelated) is None


@pytest.mark.parametrize('field', ['sha256', 'run_id', 'formal_directory', 'archive'])
def test_invalid_current_publication_registration_is_rejected(tmp_path, field):
    directory, report, state, identity = completed(tmp_path)
    index = strategy_publication_index(tmp_path, directory)
    record = json.loads(index.read_text())
    record[field] = '../invalid' if field == 'archive' else 'invalid'
    index.write_text(json.dumps(record))
    with pytest.raises(ValueError):
        strategy_task_record(tmp_path, directory)


def test_backend_version_check_reads_completed_archive(tmp_path, monkeypatch):
    directory, report, state, identity = completed(tmp_path)
    state['backend_options'].update(dependency_files=[], include=[])
    monkeypatch.setattr(strategies, 'strategy_inputs', lambda *a, **k: ({}, 'v'))
    monkeypatch.setattr(strategies, 'strategy_support_files', lambda *a, **k: [])
    assert strategies.strategy_input_errors(state) == []
    (directory/'rules_strategy_goal.thy').write_text('changed')
    assert strategies.strategy_input_errors(state)


def test_regeneration_preserves_proof_using_report_owner(tmp_path, monkeypatch):
    directory, report, previous, identity = package(tmp_path)
    previous['target_files'].update(
        goal_file=(directory/'rules_strategy_goal.thy').relative_to(tmp_path).as_posix(),
        goal_check_file=(directory/'rules_strategy_goal_check.thy').relative_to(tmp_path).as_posix(),
        proof_manual_file=(directory/'rules_strategy_proof.thy').relative_to(tmp_path).as_posix())
    (directory/'rules_strategy_goal_check.thy').write_text('check')
    (directory/'rules_strategy_proof.thy').write_text('proved-body')
    (report/'controller_state.json').write_text(json.dumps(previous))
    cleanup(previous, snapshot(directory), {'status':'passed'})
    current = dict(previous, run_id='new-run', phase='strategy-generation')
    monkeypatch.setattr(strategies, '_load_state', lambda _: previous)
    output = tmp_path/'candidate'
    output.mkdir()
    expected = {key:(tmp_path/value).read_bytes() for key,value in previous['target_files'].items()
                if key in {'goal_file','goal_check_file','proof_manual_file'}}
    for key in ('goal_file','goal_check_file'):
        (output/Path(previous['target_files'][key]).name).write_bytes(expected[key])
    (output/'rules_strategy_proof.thy').write_text('sorry-template')
    strategies.preserve_strategy_proof(current, output, expected)
    assert (output/'rules_strategy_proof.thy').read_text() == 'proved-body'
    assert current['phase'] == 'strategy-generation'
