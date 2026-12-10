"""Publication retries do not bypass proof acceptance or overwrite conflicts."""
import copy
import sys
from pathlib import Path

import pytest

SCRIPTS = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(SCRIPTS / n) for n in ('verification-orchestrator', 'vc-proving')]
from isabelle_backend.final import can_retry_final_apply
from controller_cli import build_parser


def candidate():
    return dict(backend='isabelle', phase='final-apply', run_control={'status': 'active'},
        current_blockers=[{'failure_class': 'final-check', 'message': 'budget exhausted'}],
        final_candidate={'round': 'r'}, current={'vc-proving': 'r'}, final_apply=None, final_apply_transaction=None,
        attempts={'r': {'phase': 'vc-proving', 'status': 'accepted', 'groups': {'one': {'status': 'accepted'}}}})


def test_retry_is_explicit_and_does_not_mutate_candidate():
    state = candidate()
    before = copy.deepcopy(state)
    assert can_retry_final_apply(state)
    assert state == before
    args = build_parser().parse_args(['retry-final-apply', '--run', 'case', '--reason', 'lock available'])
    assert args.reason == 'lock available'


@pytest.mark.parametrize('change', ['paused', 'rocq', 'unaccepted', 'worker', 'transaction', 'applied', 'wrong-phase', 'no-error', 'stale-round'])
def test_retry_rejects_unsafe_states(change):
    state = candidate()
    if change == 'paused': state['run_control']['status'] = 'paused'
    if change == 'rocq': state['backend'] = 'rocq'
    if change == 'unaccepted': state['attempts']['r']['groups']['one']['status'] = 'prepared'
    if change == 'worker': state['attempts']['other'] = {'status': 'running'}
    if change == 'transaction': state['final_apply_transaction'] = {'status': 'applied'}
    if change == 'applied': state['final_apply'] = {'status': 'applied'}
    if change == 'wrong-phase': state['phase'] = 'final-check'
    if change == 'no-error': state['current_blockers'] = []
    if change == 'stale-round': state['current']['vc-proving'] = 'newer'
    assert not can_retry_final_apply(state)
