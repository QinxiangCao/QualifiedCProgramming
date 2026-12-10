"""Real process locks, FIFO admission and independent Isabelle check budgets."""
import json
import multiprocessing
import os
from pathlib import Path
import sys
import time
from contextlib import contextmanager

import pytest

SCRIPTS = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(SCRIPTS / name) for name in ("vc-proving", "verification-orchestrator")]
from isabelle_backend.locks import fifo_lock, try_lock, unlock
from isabelle_backend import tooling as tooling
def worker(lock, tag, events, hold=None, signal=None, crash=False):
    if signal:
        os.environ["QCP_CONTROLLER_CONTROL_SIGNAL"] = signal
    else:
        os.environ.pop("QCP_CONTROLLER_CONTROL_SIGNAL", None)
    try:
        with fifo_lock(Path(lock), timeout=45):
            events.put((tag, "entered"))
            if crash:
                events.close()
                events.join_thread()
                os._exit(42)
            if hold:
                hold.wait(45)
            else:
                time.sleep(0.05)
    except BaseException as error:
        events.put((tag, type(error).__name__))


def wait_registered(directory, count):
    deadline = time.monotonic() + 30
    while time.monotonic() < deadline:
        if len(list((directory / "requests-v1").glob("*.lock"))) >= count:
            return
        time.sleep(0.02)
    pytest.fail("request did not register")


def finish(processes):
    for process in processes:
        process.join(4)
        if process.is_alive():
            process.terminate()
            process.join(3)


def registry_worker(root, events, number):
    import argparse
    from contextlib import redirect_stdout
    import io
    from unittest.mock import patch
    from isabelle_backend.strategies import init_strategy_run
    root = Path(root)
    args = argparse.Namespace(main_root=str(root), case='rules', strategy_source='QCP_examples/verification/rules.strategies',
        isabelle_config='rules.tsv', isabelle_session='Rules', isabelle_command_json='["isabelle"]',
        dependency_file=[], include=[], timestamp='2026102800000' + str(number), max_witnesses_per_group=12,
        max_parallel_group_workers=2, arch='32', endian='big', strategy_registry=None)
    output = io.StringIO()
    with redirect_stdout(output), patch('isabelle_backend.strategies.parsed_strategy_sources',
                                       return_value=[root / args.strategy_source]):
        assert init_strategy_run(args) == 0
    events.put(json.loads(output.getvalue())['run_id'])


def test_concurrent_registry_creation_reuses_one_task(tmp_path):
    (tmp_path / 'QCP_examples/verification').mkdir(parents=True)
    (tmp_path / 'QCP_examples/verification/rules.strategies').write_text('id : 1\n', encoding='utf-8')
    (tmp_path / 'rules.tsv').write_text('interface_version\t1\n', encoding='utf-8')
    ctx = multiprocessing.get_context('spawn')
    events = ctx.Queue()
    children = [ctx.Process(target=registry_worker, args=(str(tmp_path), events, i)) for i in range(3)]
    try:
        for child in children:
            child.start()
        identities = [events.get(timeout=45) for _ in children]
        assert len(set(identities)) == 1
    finally:
        finish(children)
    assert all(p.exitcode == 0 for p in children)
    assert len(list((tmp_path / 'reports').iterdir())) == 1


def test_fifo_across_processes_and_existing_heap_lock(tmp_path):
    ctx = multiprocessing.get_context("spawn")
    events = ctx.Queue()
    lock = tmp_path / "controller.lock"
    legacy = try_lock(lock)
    children = []
    try:
        for number in range(3):
            child = ctx.Process(target=worker, args=(str(lock), str(number), events))
            child.start(); children.append(child)
            wait_registered(tmp_path, number + 1)
        assert events.empty()
        unlock(legacy); legacy = None
        assert [events.get(timeout=30) for _ in children] == [(str(n), "entered") for n in range(3)]
    finally:
        if legacy:
            unlock(legacy)
        finish(children)
    assert all(child.exitcode == 0 for child in children)
    assert not list((tmp_path / "requests-v1").iterdir())


@pytest.mark.parametrize("dead_holder", [False, True])
def test_crashed_request_or_holder_does_not_block_successor(tmp_path, dead_holder):
    ctx = multiprocessing.get_context("spawn")
    events = ctx.Queue()
    lock = tmp_path / "controller.lock"
    legacy = None if dead_holder else try_lock(lock)
    child = ctx.Process(target=worker, args=(str(lock), "dead", events, None, None, dead_holder))
    successor = ctx.Process(target=worker, args=(str(lock), "next", events))
    try:
        child.start()
        if dead_holder:
            assert events.get(timeout=30) == ("dead", "entered")
            child.join(30)
            assert child.exitcode == 42
        else:
            wait_registered(tmp_path, 1)
            child.terminate(); child.join(4)
        successor.start()
        if legacy:
            unlock(legacy); legacy = None
        assert events.get(timeout=30) == ("next", "entered")
    finally:
        if legacy:
            unlock(legacy)
        finish([p for p in (child, successor) if p.pid])
    assert successor.exitcode == 0


def test_cancelled_waiter_removes_its_request(tmp_path):
    ctx = multiprocessing.get_context("spawn")
    events = ctx.Queue()
    signal = tmp_path / "signal.json"
    signal.write_text('{"status":"active"}', encoding="utf-8")
    lock = tmp_path / "controller.lock"
    legacy = try_lock(lock)
    child = ctx.Process(target=worker, args=(str(lock), "cancel", events, None, str(signal)))
    try:
        child.start(); wait_registered(tmp_path, 1)
        signal.write_text('{"status":"paused"}', encoding="utf-8")
        assert events.get(timeout=30) == ("cancel", "ProcessCancelled")
        child.join(4)
        assert not list((tmp_path / "requests-v1").iterdir())
    finally:
        unlock(legacy)
        finish([child])


def test_wait_timeout_and_stale_timestamp_cannot_steal_lock(tmp_path):
    lock = tmp_path / "controller.lock"
    legacy = try_lock(lock)
    try:
        with pytest.raises(TimeoutError):
            with fifo_lock(lock, timeout=0.08):
                pytest.fail("legacy heap lock was bypassed")
        assert not list((tmp_path / "requests-v1").iterdir())
    finally:
        unlock(legacy)


def test_registry_lock_is_independent_of_build_lock(tmp_path, monkeypatch):
    monkeypatch.setattr(tooling.tempfile, "gettempdir", lambda: str(tmp_path))
    with tooling.parent_build_lock(tmp_path):
        with tooling.strategy_registry_lock(tmp_path):
            assert (tmp_path / ".tmp/isabelle-strategy-tasks.lock").is_file()


def test_outer_checker_does_not_serialize_private_builds(tmp_path, monkeypatch):
    from isabelle_backend import process as isabelle_process
    monkeypatch.setattr(isabelle_process, 'ensure_previous_checks', lambda: None)
    clock = [0.0]
    monkeypatch.setattr(tooling.time, "monotonic", lambda: clock[0])
    @contextmanager
    def queue(*args, **kwargs):
        assert kwargs["timeout"] == 0.5
        clock[0] = 4.0
        yield
    seen = []
    def run(*args, **kwargs):
        seen.append(kwargs["timeout_seconds"])
        clock[0] = 6.0
        return {"status": "passed", "returncode": 0}
    monkeypatch.setattr(tooling, "parent_build_lock", queue)
    monkeypatch.setattr(tooling, "run_tool", run)
    result = tooling.run_check({"main_root": str(tmp_path)}, ["check"], label="test",
                               report=tmp_path / "check.json", budgets=(0.5, 0.25))
    assert seen == [120.75]
    assert result["runtime"]["queue_seconds"] == 0.0
    assert result["runtime"]["execution_seconds"] == 6.0
    assert json.loads((tmp_path / "check-runtime.json").read_text())["outcome"] == "passed"


def test_private_permit_timeout_does_not_launch_scala(tmp_path, monkeypatch):
    sys.path.insert(0, str(SCRIPTS.parents[1] / 'Isabelle/CPredInterface/tools'))
    import private_build
    @contextmanager
    def queue(*args, **kwargs):
        raise TimeoutError("queue expired")
        yield
    monkeypatch.setattr(private_build, 'identity', lambda *a: {'user': 'heap'})
    monkeypatch.setattr(private_build, 'permit', queue)
    monkeypatch.setattr(private_build, 'contained', lambda *a, **k: pytest.fail('Scala launched'))
    with pytest.raises(TimeoutError, match='queue expired'):
        private_build.run(['isabelle'], dirs=[], session='Check', output=tmp_path / 'private', timeout=1)
    assert json.loads((tmp_path / 'private/runtime.json').read_text())['execution_seconds'] == 0


@pytest.mark.parametrize("value", ["0", "-1", "nan", "inf", "bad"])
def test_invalid_budget_is_rejected(value, monkeypatch):
    monkeypatch.setenv("QCP_ISABELLE_QUEUE_TIMEOUT_SECONDS", value)
    with pytest.raises(ValueError):
        tooling.check_budgets()


def test_invalid_execution_budget_is_rejected(monkeypatch):
    monkeypatch.setenv("QCP_ISABELLE_EXEC_TIMEOUT_SECONDS", "0")
    with pytest.raises(ValueError):
        tooling.check_budgets()


def test_invalid_budget_prevents_package_work(tmp_path, monkeypatch):
    monkeypatch.setenv('QCP_ISABELLE_EXEC_TIMEOUT_SECONDS', 'inf')
    with pytest.raises(ValueError):
        tooling.check_package({}, tmp_path, mode='templates', report=tmp_path / 'check.json')
    assert not list(tmp_path.iterdir())


def test_execution_timeout_has_distinct_outcome(tmp_path, monkeypatch):
    from isabelle_backend import process as isabelle_process
    monkeypatch.setattr(isabelle_process, 'ensure_previous_checks', lambda: None)
    @contextmanager
    def queue(*args, **kwargs):
        yield
    monkeypatch.setattr(tooling, 'parent_build_lock', queue)
    monkeypatch.setattr(tooling, 'run_tool', lambda *a, **k: {'status': 'failed', 'returncode': 124})
    result = tooling.run_check({'main_root': str(tmp_path)}, ['check'], label='test', budgets=(1, 1))
    assert result['runtime']['outcome'] == 'execution-timeout'


def test_previous_report_cannot_replace_current_failed_timing(tmp_path, monkeypatch):
    report = tmp_path / 'previous.json'
    report.write_text(json.dumps({'build_runtime': {'outcome': 'passed', 'queue_seconds': 12345}}))
    monkeypatch.setattr(tooling, 'run_tool', lambda *a, **k: {'status': 'failed', 'returncode': 124})
    result = tooling.run_check({'main_root': str(tmp_path)}, ['check'], label='test', report=report, budgets=(1,1))
    assert result['runtime']['outcome'] == 'execution-timeout'
    assert result['runtime']['queue_seconds'] != 12345


def test_diagnostic_write_error_does_not_replace_cancellation(tmp_path, monkeypatch):
    from process_adapter import ProcessCancelled
    import atomic_file
    @contextmanager
    def queue(*args, **kwargs):
        raise ProcessCancelled('cancelled')
        yield
    def denied(*args, **kwargs):
        raise PermissionError('read-only log')
    monkeypatch.setattr(tooling, 'run_tool', lambda *a, **k: (_ for _ in ()).throw(ProcessCancelled('cancelled')))
    monkeypatch.setattr(atomic_file, 'atomic_write_text', denied)
    with pytest.raises(ProcessCancelled):
        tooling.run_check({'main_root': str(tmp_path)}, ['check'], label='test',
                          report=tmp_path / 'check.json', budgets=(1, 1))


def test_strategy_wrapper_preserves_nested_phase_budgets(tmp_path, monkeypatch):
    from isabelle_backend.strategies import strategy_action_budget
    registry = tmp_path / 'registry.json'
    registry.write_text('{"A": {}, "B": {}}', encoding='utf-8')
    monkeypatch.setenv('QCP_ISABELLE_QUEUE_TIMEOUT_SECONDS', '123')
    monkeypatch.setenv('QCP_ISABELLE_EXEC_TIMEOUT_SECONDS', '456')
    state = {'main_root': str(tmp_path), 'backend_options': {}, 'strategy_dependencies': [{'identity':'A'},{'identity':'B'}]}
    assert strategy_action_budget(state, 'prepare-strategy') == 3 * (1800 + 1800 + 2 * 123 + 456 + 60)
    assert strategy_action_budget(state, 'step') == 1800


def test_child_prepare_invocation_receives_aggregate_budget(tmp_path, monkeypatch):
    from isabelle_backend import strategies as strategies
    import controller_invocations
    (tmp_path / 'registry.json').write_text('{"A": {}}', encoding='utf-8')
    state = {'main_root': str(tmp_path), 'run_root': str(tmp_path / 'parent'),
             'strategy_dependencies': [{'run_id': 'child', 'identity': 'A'}]}
    child = {'main_root': str(tmp_path), 'phase': 'strategy-generation',
             'backend_options': {'strategy_registry': 'registry.json'}}
    states = iter([state, child, {**child, 'phase': 'dependencies'}])
    monkeypatch.setattr(strategies, '_load_state', lambda _: next(states))
    monkeypatch.setattr(strategies, 'ensure_dependencies', lambda *a, **k: {'status': 'passed'})
    monkeypatch.setattr(controller_invocations, 'invocation', lambda *a: {'argv': ['controller', 'prepare-strategy']})
    calls = []
    def run(*args, **kwargs):
        calls.append(kwargs)
        return {'status': 'passed'}
    monkeypatch.setattr(strategies, 'run_tool', run)
    assert strategies.stage_dependency_templates(state, tmp_path)['status'] == 'passed'
    assert calls[0]['timeout_seconds'] == strategies.strategy_action_budget(child, 'prepare-strategy')
