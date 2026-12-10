"""A shared strategy is prepared once without weakening publication checks."""
from concurrent.futures import ThreadPoolExecutor
from copy import deepcopy
from pathlib import Path
from threading import Event, Lock
import sys

import pytest

ROOT = Path(__file__).resolve().parents[3]
sys.path[:0] = [str(ROOT / '.agents/scripts' / name) for name in
               ('verification-orchestrator', 'vc-proving', 'common')]
import controller_rounds
from isabelle_backend import strategies


def fixture(monkeypatch, tmp_path):
    report = tmp_path / 'reports' / 'shared'
    report.mkdir(parents=True)
    state = {'main_root': str(tmp_path), 'report_root': str(report),
             'phase': 'strategy-generation', 'run_control': {'status': 'active'}}
    monkeypatch.setattr(controller_rounds, 'require_action',
                        lambda s, action: None if s['phase'] == 'strategy-generation'
                        else pytest.fail('preparation was not the current action'))
    monkeypatch.setattr(controller_rounds, 'derive_actions', lambda s: [])
    monkeypatch.setattr(strategies, 'check_budgets', lambda: (5, 5))
    monkeypatch.setattr(strategies, 'strategy_input_errors', lambda s: [])
    monkeypatch.setattr(strategies, 'load_run', lambda args: deepcopy(state))
    return state


def test_two_callers_prepare_once(monkeypatch, tmp_path, capsys):
    state = fixture(monkeypatch, tmp_path)
    entered, second_loaded, release = Event(), Event(), Event()
    calls = []
    mutex = Lock()

    def load(args):
        snapshot = deepcopy(state)
        if entered.is_set():
            second_loaded.set()
        return snapshot

    def prepare(args, current):
        with mutex:
            calls.append(current['phase'])
        entered.set()
        assert release.wait(5)
        state['phase'] = 'dependencies'
        return 0

    monkeypatch.setattr(strategies, 'load_run', load)
    monkeypatch.setattr(strategies, '_prepare_strategy_locked', prepare)
    with ThreadPoolExecutor(max_workers=2) as pool:
        first = pool.submit(strategies.prepare_strategy, object())
        assert entered.wait(5)
        second = pool.submit(strategies.prepare_strategy, object())
        assert second_loaded.wait(5)
        release.set()
        assert first.result(timeout=5) == second.result(timeout=5) == 0
    assert calls == ['strategy-generation']
    assert '"already_prepared": true' in capsys.readouterr().out


@pytest.mark.parametrize('changed', ['input', 'paused'])
def test_waiter_revalidates_current_inputs_and_control(monkeypatch, tmp_path, changed):
    state = fixture(monkeypatch, tmp_path)
    reads = 0

    def load(args):
        nonlocal reads
        reads += 1
        current = deepcopy(state)
        if reads > 1:
            current['phase'] = 'dependencies'
            if changed == 'paused':
                current['run_control']['status'] = 'paused'
        return current

    monkeypatch.setattr(strategies, 'load_run', load)
    monkeypatch.setattr(strategies, 'strategy_input_errors',
                        lambda s: ['source changed'] if changed == 'input' else [])
    monkeypatch.setattr(strategies, '_prepare_strategy_locked',
                        lambda *a: pytest.fail('must not regenerate changed inputs'))
    assert strategies.prepare_strategy(object()) == 1


def test_failure_releases_lock_without_advancing_state(monkeypatch, tmp_path):
    state = fixture(monkeypatch, tmp_path)

    def fail(*args):
        raise ValueError('publication conflict')

    monkeypatch.setattr(strategies, '_prepare_strategy_locked', fail)
    with pytest.raises(ValueError, match='publication conflict'):
        strategies.prepare_strategy(object())
    assert state['phase'] == 'strategy-generation'
    monkeypatch.setattr(strategies, '_prepare_strategy_locked', lambda *args: 7)
    assert strategies.prepare_strategy(object()) == 7


def test_paused_generation_does_not_start(monkeypatch, tmp_path):
    state = fixture(monkeypatch, tmp_path)
    state['run_control']['status'] = 'paused'
    monkeypatch.setattr(strategies, '_prepare_strategy_locked',
                        lambda *a: pytest.fail('paused task must not generate'))
    assert strategies.prepare_strategy(object()) == 1


def test_unrelated_phase_is_not_prepared(monkeypatch, tmp_path):
    state = fixture(monkeypatch, tmp_path)
    reads = 0

    def load(args):
        nonlocal reads
        reads += 1
        current = deepcopy(state)
        if reads > 1:
            current['phase'] = 'annotation'
        return current

    monkeypatch.setattr(strategies, 'load_run', load)
    with pytest.raises(ValueError, match='did not advance'):
        strategies.prepare_strategy(object())


def test_distinct_tasks_have_distinct_locks(monkeypatch, tmp_path):
    state = fixture(monkeypatch, tmp_path)
    entered = [Event(), Event()]
    for index in range(2):
        (tmp_path / 'reports' / str(index)).mkdir()

    def load(index):
        current = deepcopy(state)
        current['report_root'] = str(tmp_path / 'reports' / str(index))
        return current

    def prepare(index, current):
        entered[index].set()
        assert entered[1 - index].wait(5)
        return 0

    monkeypatch.setattr(strategies, 'load_run', load)
    monkeypatch.setattr(strategies, '_prepare_strategy_locked', prepare)
    with ThreadPoolExecutor(max_workers=2) as pool:
        futures = [pool.submit(strategies.prepare_strategy, i) for i in range(2)]
        assert [f.result(timeout=5) for f in futures] == [0, 0]


def test_outer_budget_includes_preparation_and_heap_waits(monkeypatch, tmp_path):
    monkeypatch.setattr(strategies, 'check_budgets', lambda: (20, 30))
    state = {'main_root': str(tmp_path), 'strategy_dependencies': []}
    assert strategies.strategy_action_budget(state, 'prepare-strategy') == 1800 + 1800 + 40 + 30 + 60
    assert strategies.strategy_action_budget(state, 'step') == 1800
