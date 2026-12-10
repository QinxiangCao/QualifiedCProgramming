"""Published proof text may seed a new task, never complete it."""
import json
from pathlib import Path
import sys
import pytest
SCRIPTS=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(SCRIPTS/n) for n in ('verification-orchestrator','vc-proving')]
from isabelle_backend import strategies as strategies
from path_utils import target_files_for_strategy


def fixture(root):
    targets=target_files_for_strategy('QCP_examples/demo/rules.strategies','rules')
    state=dict(main_root=str(root),run_root=str(root/'run'),phase='dependencies',target_files=targets,
               backend_options=dict(strategy_layout='source-tree-v1',arch='32',endian='big',session='Rules'))
    formal=root/targets['formal_directory'];formal.mkdir(parents=True)
    output=root/'candidate';output.mkdir()
    expected=dict(goal_file=b'goal',goal_check_file=b'check',proof_manual_file=b'proved source')
    for role,value in expected.items():
        name=Path(targets[role]).name;(formal/name).write_bytes(value)
        (output/name).write_bytes(value if role!='proof_manual_file' else b'sorry')
    marker=dict(format=1,source=targets['source_file'],arch='32',endian='big',session='Rules',files_sha256={p.name:strategies.fingerprint(p) for p in formal.iterdir()})
    (formal/'PUBLIC_STRATEGY_PACKAGE.json').write_text(json.dumps(marker))
    return state,output,expected,formal


def test_public_source_preserves_proof_without_loading_history(tmp_path,monkeypatch):
    state,output,expected,_=fixture(tmp_path)
    monkeypatch.setattr(strategies,'_load_state',lambda *a:pytest.fail('Historical state must not be used'))
    strategies.preserve_strategy_proof(state,output,expected)
    assert (output/'rules_strategy_proof.thy').read_bytes()==b'proved source'
    assert state['phase']=='dependencies'


@pytest.mark.parametrize('change',['goal','profile','proof'])
def test_invalid_public_source_is_rejected(tmp_path,change):
    state,output,expected,formal=fixture(tmp_path)
    if change=='goal':(output/'rules_strategy_goal.thy').write_bytes(b'changed goal')
    elif change=='profile':state['backend_options']['arch']='64'
    else:(formal/'rules_strategy_proof.thy').write_bytes(b'changed proof')
    with pytest.raises(ValueError):strategies.preserve_strategy_proof(state,output,expected)
    assert (output/'rules_strategy_proof.thy').read_bytes()==b'sorry'
