"""Relocation preserves proof bytes and never rewrites historical task state."""
import hashlib
import json
from pathlib import Path
import sys

import pytest

SCRIPTS = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(SCRIPTS/name) for name in ('vc-proving','verification-orchestrator')]
sys.path.insert(0,str(Path(__file__).resolve().parents[4]/'Isabelle/CPredInterface/tools'))
from path_utils import target_files_for_strategy
from isabelle_backend.relocation import validate_relocated_owner, case_strategy_directories
from isabelle_backend import strategies as strategies
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


@pytest.mark.parametrize('changed',[False,True])
@pytest.mark.parametrize('windows_path',[False,True])
def test_relocated_input_requires_original_digest(tmp_path,changed,windows_path):
    source=tmp_path/'case.c'
    source.write_bytes(b'int f(void) {return 0;}\n')
    expected=digest(source)
    original='Z:\\old\\case.c' if windows_path else str(tmp_path/'old/case.c')
    if changed:
        source.write_bytes(b'different source')
    from package_paths import same_content_path
    if changed:
        with pytest.raises(ValueError):same_content_path(original,expected,tmp_path)
    else:assert same_content_path(original,expected,tmp_path)==source.resolve()


def fixture(tmp_path):
    source = 'QCP_examples/verification/rules.strategies'
    old = target_files_for_strategy(source,'rules','a'*64,layout='versioned-v1')
    target = target_files_for_strategy(source,'rules')
    directory = tmp_path/target['formal_directory']
    directory.mkdir(parents=True)
    for name, data in [('ROOT',b'root'),('rules_strategy_goal.thy',b'goal'),
                       ('rules_strategy_goal_check.thy',b'check'),('rules_strategy_proof.thy',b'proof')]:
        (directory/name).write_bytes(data)
    state = dict(run_id='rules-old', case='rules', backend='isabelle', task_kind='strategy',phase='done',
        target_files=old,backend_options=dict(strategy_version='a'*64,arch='32',endian='big',session='Rules'))
    state_path = tmp_path/'reports/rules-old/controller_state.json'
    state_path.parent.mkdir(parents=True)
    state_path.write_text(json.dumps(state))
    hashes = {p.name:digest(p) for p in directory.iterdir()}
    receipt_path = state_path.parent/'final-check/project-check.json'
    receipt_path.parent.mkdir()
    receipt_path.write_text(json.dumps(dict(mode='strict',returncode=0,status='strictly-proved',input_sha256=hashes)))
    owner = dict(format=2,kind='relocated-completed-strategy',run_id='rules-old',source=source,
        relocated_from=old['formal_directory'],version='a'*64,arch='32',endian='big',session='Rules',
        state_sha256=digest(state_path),receipt_sha256=digest(receipt_path),files_sha256=hashes)
    (directory/'STRATEGY_TASK.json').write_text(json.dumps(owner))
    return state, target, directory, owner


def test_relocated_proof_is_bound_to_original_strict_receipt(tmp_path):
    previous, expected, directory, owner = fixture(tmp_path)
    assert validate_relocated_owner(tmp_path,directory,owner,previous) == expected


@pytest.mark.parametrize('change',['proof','state','receipt','profile','source','destination','traversal'])
def test_relocation_tampering_rejected(tmp_path,change):
    previous, expected, directory, owner = fixture(tmp_path)
    if change == 'proof':
        (directory/'rules_strategy_proof.thy').write_bytes(b'changed')
    elif change == 'state':
        (tmp_path/'reports/rules-old/controller_state.json').write_text('{}')
    elif change == 'receipt':
        (tmp_path/'reports/rules-old/final-check/project-check.json').write_text('{}')
    elif change == 'profile':
        owner['arch']='64'
    elif change == 'source':
        owner['source']='QCP_examples/demo/rules.strategies'
    elif change == 'destination':
        directory=tmp_path/'other'
    else:
        owner['run_id']='../../outside'
    with pytest.raises((ValueError,OSError)):
        validate_relocated_owner(tmp_path,directory,owner,previous)


def test_case_uses_new_paths_without_changing_historical_state(tmp_path):
    previous, expected, directory, owner = fixture(tmp_path)
    state_path=tmp_path/'reports/rules-old/controller_state.json'
    before=state_path.read_bytes()
    case=tmp_path/'Isabelle/examples/demo/case'
    case.mkdir(parents=True)
    (case/'STRATEGY_DEPENDENCIES.json').write_text(json.dumps(dict(
        strategy_sources=[owner['source']],check_directories=[expected['formal_directory']])))
    assert case_strategy_directories(tmp_path,case)==[directory]
    assert state_path.read_bytes()==before


@pytest.mark.parametrize('wrong_directory',[False,True])
def test_live_task_paths_still_follow_source_owner(tmp_path,wrong_directory):
    target=target_files_for_strategy('QCP_examples/verification/rules.strategies','rules')
    path=tmp_path/('other' if wrong_directory else target['formal_directory'])
    path.mkdir(parents=True)
    (path/'ROOT').write_text('session Rules = HOL + theories Main')
    (path/'STRATEGY_TASK.json').write_text(json.dumps(dict(format=1,layout='source-tree-v1',
        source='QCP_examples/verification/rules.strategies')))
    case=tmp_path/'Isabelle/examples/demo/case'
    case.mkdir(parents=True)
    (case/'STRATEGY_DEPENDENCIES.json').write_text(json.dumps(dict(
        strategy_sources=['QCP_examples/verification/rules.strategies'],
        check_directories=[path.relative_to(tmp_path).as_posix()])))
    if wrong_directory:
        with pytest.raises(ValueError,match='source ownership'):
            case_strategy_directories(tmp_path,case)
    else:
        assert case_strategy_directories(tmp_path,case)==[path]


def test_relocated_proof_text_can_be_rechecked_by_new_task(tmp_path,monkeypatch):
    previous, expected, directory, owner = fixture(tmp_path)
    monkeypatch.setattr(strategies,'_load_state',lambda _:previous)
    state=dict(main_root=str(tmp_path),run_root=str(tmp_path/'verification_runs/new'),run_id='new',
        target_files=expected,backend_options=dict(strategy_layout='source-tree-v1',arch='32',endian='big',session='Rules'))
    candidate=tmp_path/'candidate'
    candidate.mkdir()
    for name in ['rules_strategy_goal.thy','rules_strategy_goal_check.thy']:
        (candidate/name).write_bytes((directory/name).read_bytes())
    expected_bytes=dict(goal_file=b'goal',goal_check_file=b'check',proof_manual_file=b'proof')
    strategies.preserve_strategy_proof(state,candidate,expected_bytes)
    assert (candidate/'rules_strategy_proof.thy').read_bytes()==b'proof'
    assert 'final_check' not in state
