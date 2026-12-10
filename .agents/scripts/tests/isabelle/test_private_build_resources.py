"""Heap permit isolation, legacy cleanup guards and private build dispatch."""
import json
import multiprocessing
import os
from pathlib import Path
import sys
import time

import pytest

SCRIPTS = Path(__file__).resolve().parents[2]
ROOT = SCRIPTS.parents[1]
sys.path[:0] = [str(SCRIPTS / 'vc-proving'), str(ROOT / 'Isabelle/CPredInterface/tools')]
from isabelle_backend import build_resources as resources
from isabelle_backend import process
import private_build


@pytest.fixture(autouse=True)
def isolated_legacy_registry(monkeypatch):
    monkeypatch.setattr(process, 'legacy_process_directory', lambda: None)


def worker(base, tag, events, release, write=False, jobs='2'):
    import tempfile
    tempfile.tempdir = base
    if jobs is None:
        os.environ.pop('QCP_ISABELLE_CHECK_JOBS', None)
    else:
        os.environ['QCP_ISABELLE_CHECK_JOBS'] = jobs
    with resources.permit({'user': base}, write=write, output=Path(base) / tag, timeout=15) as scope:
        events.put((tag, 'enter', scope))
        release.wait(15)
        events.put((tag, 'exit', scope))


def test_default_concurrency_is_two(monkeypatch):
    monkeypatch.delenv('QCP_ISABELLE_CHECK_JOBS', raising=False)
    assert resources.concurrency() == 2


@pytest.mark.parametrize('jobs', [None, '2'])
def test_two_readers_overlap_and_writer_excludes_late_reader(tmp_path, jobs):
    ctx = multiprocessing.get_context('spawn')
    events = ctx.Queue()
    release = [ctx.Event() for _ in range(4)]
    children = [ctx.Process(target=worker, args=(str(tmp_path), str(i), events, release[i], i == 2, jobs))
                for i in range(4)]
    try:
        children[0].start()
        first = events.get(timeout=15)
        children[1].start()
        second = events.get(timeout=15)
        assert first[0:2] == ('0', 'enter') and second[0:2] == ('1', 'enter')
        assert set(first[2]['slots']).isdisjoint(second[2]['slots'])
        children[2].start()
        # The writer registers at the FIFO gate before the late reader starts.
        deadline = time.monotonic() + 10
        base = tmp_path / '.qcp-checks' / resources.store_key({'user': str(tmp_path)})
        while not list((base / 'requests-v1').glob('*.lock')):
            assert time.monotonic() < deadline
            time.sleep(.02)
        children[3].start()
        release[0].set(); release[1].set()
        messages = [events.get(timeout=15) for _ in range(3)]
        assert {(m[0], m[1]) for m in messages} == {('0', 'exit'), ('1', 'exit'), ('2', 'enter')}
        release[2].set()
        assert events.get(timeout=15)[0:2] == ('2', 'exit')
        assert events.get(timeout=15)[0:2] == ('3', 'enter')
    finally:
        for event in release: event.set()
        for child in children:
            if child.pid:
                child.join(5)
                if child.is_alive(): child.terminate(); child.join(3)
    assert all(c.exitcode == 0 for c in children)


def test_serial_reader_owns_both_physical_slots(tmp_path, monkeypatch):
    monkeypatch.setattr('tempfile.tempdir', str(tmp_path))
    monkeypatch.setenv('QCP_ISABELLE_CHECK_JOBS', '1')
    with resources.permit({'user': str(tmp_path)}, output=tmp_path / 'one') as scope:
        assert set(scope['slots']) == {0, 1}


def scope(slot, access='read', store='heap'):
    return dict(store=store, slots=[slot], access=access, output=store + '-output-' + str(slot))


def test_cleanup_conflict_scope():
    assert not resources.conflicts(scope(0), scope(1))
    assert resources.conflicts(scope(0), scope(0))
    assert resources.conflicts(scope(0), scope(1, 'write'))
    assert not resources.conflicts(scope(0), scope(0, store='other'))
    assert resources.conflicts(None, scope(1))
    assert resources.conflicts(scope(1), None)


def test_incomplete_check_blocks_own_slot_writer_and_legacy_not_other_reader(tmp_path, monkeypatch):
    monkeypatch.setattr(process, 'process_directory', lambda: tmp_path)
    directory = tmp_path / ('a' * 32)
    directory.mkdir()
    record = dict(id=directory.name, platform='windows', heap_guard=True, resource_scope=scope(0))
    (directory / 'record.json').write_text(json.dumps(record))
    process.ensure_previous_checks(timeout=0, resource_scope=scope(1))
    for requested in (scope(0), scope(1, 'write'), None):
        with pytest.raises(process.ContainmentError, match='cleanup'):
            process.ensure_previous_checks(timeout=0, resource_scope=requested)
    record.pop('resource_scope')
    (directory / 'record.json').write_text(json.dumps(record))
    with pytest.raises(process.ContainmentError):
        process.ensure_previous_checks(timeout=0, resource_scope=scope(1))


def test_heap_ledger_covers_different_process_registries(tmp_path, monkeypatch):
    unrelated = tmp_path / 'other-registry'
    unrelated.mkdir()
    monkeypatch.setattr(process, 'process_directory', lambda: unrelated)
    ledger = tmp_path / 'heap' / 'active'
    ledger.mkdir(parents=True)
    directory = tmp_path / ('b' * 32)
    directory.mkdir()
    previous = {**scope(0), 'ledger_directory': str(ledger)}
    record = dict(id=directory.name, platform='windows', heap_guard=True, resource_scope=previous)
    (directory / 'record.json').write_text(json.dumps(record))
    (ledger / (directory.name + '.json')).write_text(json.dumps(dict(id=directory.name, directory=str(directory.resolve()))))
    requested = {**scope(1, 'write'), 'ledger_directory': str(ledger)}
    with pytest.raises(process.ContainmentError, match='cleanup'):
        process.ensure_previous_checks(timeout=0, resource_scope=requested)
    process.ensure_previous_checks(timeout=0, resource_scope={**scope(1), 'ledger_directory': str(ledger)})
    process._receipt(directory, record, cleanup_complete=True)
    assert not list(ledger.iterdir())
    process.ensure_previous_checks(timeout=0, resource_scope=requested)


def test_overridden_log_directory_cannot_hide_unscoped_legacy_record(tmp_path, monkeypatch):
    current, legacy = tmp_path / 'current', tmp_path / 'legacy'
    current.mkdir(); legacy.mkdir()
    monkeypatch.setattr(process, 'process_directory', lambda: current)
    monkeypatch.setattr(process, 'legacy_process_directory', lambda: legacy)
    old = legacy / ('c' * 32)
    old.mkdir()
    record = dict(id=old.name, heap_guard=True, platform='windows')
    (old / 'record.json').write_text(json.dumps(record))
    with pytest.raises(process.ContainmentError, match='cleanup'):
        process.ensure_previous_checks(timeout=0, resource_scope=scope(1))
    process._receipt(old, record, cleanup_complete=True)
    process.ensure_previous_checks(timeout=0, resource_scope=scope(1))


def test_audit_is_retained_only_when_cleanup_is_unconfirmed(tmp_path):
    retained = None
    with pytest.raises(process.ContainmentError):
        with private_build.audit_directory(prefix='unconfirmed-', dir=tmp_path) as directory:
            retained = Path(directory)
            (retained / 'evidence').touch()
            raise process.ContainmentError('cleanup unconfirmed')
    assert (retained / 'evidence').is_file()
    with private_build.audit_directory(prefix='normal-', dir=tmp_path) as directory:
        normal = Path(directory)
    assert not normal.exists()


def test_scala_driver_keeps_private_validation_and_exact_selection():
    code = private_build.scala_code(dirs=['/path with spaces'], session='Exact', private=Path('.'),
                                   mode='private', options=['quick_and_dirty=false'])
    assert 'requirements=requirements, sessions=List(target)' in code
    assert 'private_dir=if(shared) None else Some' in code
    assert 'val ready = build(true, true, false)' in code
    assert 'if(!shared && name != target)' in code
    assert 'build_database_server' in code
    assert 'Isabelle_Thread.fork' in code
    assert 'val target = "Exact"' in code
    assert 'override protected def start_session' in code
    assert 'QCP_PARENT_CHANGED_BEFORE_JOB' in code
    assert code.index('QCP_PARENT_CHANGED_BEFORE_JOB') < code.index('super.start_session')
    assert 'QCP_PRIVATE_SESSION_NAME_COLLISION' in code
    assert 'val checked = guarded_build()' in code


@pytest.mark.parametrize('value', ['0', '3', 'NaN', '-1'])
def test_invalid_concurrency_fails(value, monkeypatch):
    monkeypatch.setenv('QCP_ISABELLE_CHECK_JOBS', value)
    with pytest.raises(ValueError): resources.concurrency()


def contained_worker(base, tag, timeout):
    import tempfile
    tempfile.tempdir = base
    directory = Path(base)
    os.environ['QCP_ISABELLE_CHECK_JOBS'] = '2'
    os.environ['QCP_ISABELLE_PROCESS_DIRECTORY'] = str(directory / 'processes')
    os.environ['QCP_CONTROLLER_CONTROL_SIGNAL'] = str(directory / (tag + '-control.json'))
    code = ('import pathlib,time; p=pathlib.Path(' + repr(base) + '); '
            'p.joinpath(' + repr(tag + '-ready') + ').touch(); '
            'exec("while not p.joinpath(' + repr(tag + '-stop') + ').exists(): time.sleep(.05)")')
    with resources.permit({'user': base}, output=directory / tag, timeout=15) as scope_value:
        result = resources.contained([sys.executable, '-c', code], cwd=directory,
                                     timeout=timeout, scope=scope_value)
        (directory / (tag + '-result.json')).write_text(json.dumps(result.__dict__))


@pytest.mark.skipif(os.name != 'nt' and os.environ.get('QCP_TEST_SYSTEMD') != '1',
                    reason='requires the Linux systemd test environment')
@pytest.mark.parametrize('failure', ['cancel', 'owner-exit', 'timeout'])
def test_one_failed_reader_does_not_terminate_other_reader(tmp_path, failure, monkeypatch):
    ctx = multiprocessing.get_context('spawn')
    for tag in ('first', 'second'):
        (tmp_path / (tag + '-control.json')).write_text('{"status":"active"}')
    children = [ctx.Process(target=contained_worker, args=(str(tmp_path), tag,
                5 if failure == 'timeout' and tag == 'first' else 45)) for tag in ('first', 'second')]
    def wait(predicate, timeout=25):
        deadline = time.monotonic() + timeout
        while not predicate():
            assert time.monotonic() < deadline
            time.sleep(.05)
    try:
        for child in children: child.start()
        wait(lambda: all((tmp_path / (tag + '-ready')).exists() for tag in ('first', 'second')))
        if failure == 'owner-exit':
            children[0].terminate()
        elif failure == 'cancel':
            (tmp_path / 'first-control.json').write_text('{"status":"paused"}')
        children[0].join(25)
        assert not children[0].is_alive()
        registry = tmp_path / 'processes'
        monkeypatch.setattr(process, 'process_directory', lambda: registry)
        first = next(json.loads(p.read_text()) for p in registry.glob('*/record.json')
                     if json.loads(p.read_text())['owner_pid'] == children[0].pid)
        process.ensure_previous_checks(timeout=10, resource_scope=first['resource_scope'])
        certificate = registry / first['id'] / 'complete.json'
        assert json.loads(certificate.read_text())['cleanup_complete']
        assert children[1].is_alive() and not (tmp_path / 'second-result.json').exists()
        (tmp_path / 'second-stop').touch()
        children[1].join(20)
        result = json.loads((tmp_path / 'second-result.json').read_text())
        assert result['returncode'] == 0 and not result['cleanup_incomplete']
    finally:
        for tag in ('first', 'second'): (tmp_path / (tag + '-stop')).touch()
        for child in children:
            if child.pid:
                child.join(5)
                if child.is_alive(): child.terminate(); child.join(5)
