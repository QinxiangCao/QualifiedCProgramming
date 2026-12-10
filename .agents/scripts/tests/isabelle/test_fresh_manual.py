from pathlib import Path
import sys

import pytest

SCRIPTS = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(SCRIPTS / name) for name in ('verification-orchestrator', 'vc-proving')]
from isabelle_backend.proving import check_fresh_manual

FRESH = '''theory case_proof_manual imports case_goal begin
lemma proof_of_a [case_goal_vc_proofs]: "a" sorry
lemma proof_of_a_split_goal_1: "split" sorry
end
'''

def check(proved, *, aggressive=False):
    check_fresh_manual(FRESH, proved, groups=[{'witnesses': [{
        'name': 'a', 'proof_mode': 'aggressive_pre_process' if aggressive else 'LLM_pre_process',
        'split_goals': [{'name': 'a_split_goal_1'}]}]}],
        helper='case_proof_lib', goal='case_goal')

def test_proof_bodies_and_controlled_helper_import():
    check(FRESH.replace('imports case_goal', 'imports case_goal case_proof_lib').replace('sorry', 'by simp'))

def test_unused_split_may_be_absent():
    check(FRESH.replace('lemma proof_of_a_split_goal_1: "split" sorry\n', '').replace('sorry', 'by simp'))

@pytest.mark.parametrize('before,after', [
    ('"a"', '"True"'), ('"a"', '"P ==> a"'),
    ('case_goal_vc_proofs', 'other'), ('imports case_goal', 'imports Main'),
    ('begin', 'begin\ncontext assumes extra: "P" begin'),
    ('lemma proof_of_a_split_goal_1: "split" sorry\n', ''),
])
def test_reject_changed_contract(before, after):
    with pytest.raises(ValueError):
        check(FRESH.replace(before, after), aggressive=True)

def test_reject_reordered_or_duplicate_declarations():
    lines = FRESH.splitlines()
    with pytest.raises(ValueError):
        check('\n'.join([lines[0], lines[2], lines[1], lines[3]]))
    with pytest.raises(ValueError):
        check(FRESH.replace('end', 'lemma proof_of_a: "a" by simp\nend'))
