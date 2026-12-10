"""Real process containment; Linux execution tests require a service manager."""
import json
import os
from pathlib import Path
import subprocess
import sys
import time

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'vc-proving'))
from isabelle_backend import process as lifetime
FIXTURE = Path(__file__).with_name('isabelle_process_fixture.py')


@pytest.fixture(autouse=True)
def isolated_legacy_registry(monkeypatch):
    monkeypatch.setattr(lifetime, 'legacy_process_directory', lambda: None)


def until(function, timeout=30):
    deadline = time.monotonic() + timeout
    while True:
        value = function()
        if value:
            return value
        if time.monotonic() >= deadline:
            raise TimeoutError('Isabelle process test condition did not occur')
        time.sleep(.03)


def read(path):
    return json.loads(path.read_text(encoding='utf-8'))


def owner(pid):
    if os.name == 'nt':
        from isabelle_backend.process_windows import Owner
        return Owner(pid)
    return lifetime.LinuxOwner(pid, lifetime._linux_token(pid))


def kill_exact(process):
    if os.name == 'nt':
        import ctypes as C
        from isabelle_backend.process_windows import _open_process, _close, _creation, _ok
        handle = _ok(_open_process(0x100001 | 0x1000, False, process_pid(process)))
        try:
            assert _creation(handle) == process.token
            terminate = C.WinDLL('kernel32', use_last_error=True).TerminateProcess
            terminate.argtypes = [C.c_void_p, C.c_uint]
            terminate.restype = C.c_int
            _ok(terminate(handle, 137))
        finally:
            _close(handle)
    else:
        import signal
        signal.pidfd_send_signal(process.fd, signal.SIGKILL)


def process_pid(process):
    import ctypes as C
    function = C.WinDLL('kernel32', use_last_error=True).GetProcessId
    function.argtypes, function.restype = [C.c_void_p], C.c_ulong
    return function(process.handle)


def manager_available():
    if os.name == 'nt':
        return True
    if os.environ.get('QCP_TEST_SYSTEMD') != '1':
        return False
    return True


@pytest.mark.skipif(not manager_available(), reason='requires an explicitly enabled Linux systemd test environment')
@pytest.mark.parametrize('mode', ['normal', 'timeout', 'cancel', 'owner-kill', 'guardian-kill', 'root-kill'])
def test_real_containment(tmp_path, monkeypatch, mode):
    runtime = tmp_path / 'runtime'
    monkeypatch.setenv('QCP_ISABELLE_PROCESS_DIRECTORY', str(runtime))
    monkeypatch.setenv('QCP_FIXTURE_VALUE', 'environment-preserved')
    monkeypatch.setenv('PYTHONIOENCODING', 'utf-8')
    control = tmp_path / 'control.json'
    control.write_text('{"status":"active"}')
    monkeypatch.setenv('QCP_CONTROLLER_CONTROL_SIGNAL', str(control))
    with (tmp_path / 'client.log').open('wb') as log:
        client = subprocess.Popen([sys.executable, str(FIXTURE), 'client', str(tmp_path), mode], stdout=log, stderr=log)
    owners = []
    directory = None
    record = None
    try:
        until(lambda:(tmp_path / 'leaf.json').exists(), 45)
        directory = until(lambda: next(iter(runtime.glob('*/ready.json')), None)).parent
        record, ready = read(directory / 'record.json'), read(directory / 'ready.json')
        if mode != 'normal':
            for pid in (read(tmp_path / 'leaf.json')['pid'], ready['root_pid']):
                owners.append(owner(pid))
        if mode == 'cancel':
            control.write_text('{"status":"paused"}')
        elif mode == 'owner-kill':
            handle = owner(read(tmp_path / 'client.json')['pid'])
            try:
                kill_exact(handle)
            finally:
                handle.close()
        elif mode == 'guardian-kill':
            handle = owner(ready['guardian_pid'])
            try:
                kill_exact(handle)
            finally:
                handle.close()
        elif mode == 'root-kill':
            kill_exact(owners[1])
        for process in owners:
            until(process.exited, 30)
        client.wait(timeout=35)
        if mode == 'owner-kill':
            until(lambda:(directory / 'complete.json').exists() if os.name == 'nt' else lifetime._linux_empty(record), 25)
        else:
            result = read(tmp_path / 'result.json')
            if mode == 'normal':
                assert result['returncode'] == 0
                assert '中文 environment-preserved' in result['stdout']
            elif mode == 'timeout':
                assert result['returncode'] == 124
            elif mode == 'cancel':
                assert result['cancelled'] and result['returncode'] == 130
            elif mode == 'guardian-kill' and os.name == 'nt':
                assert result['cleanup_incomplete'] and result['returncode'] == 125
                lifetime.ensure_previous_checks(timeout=5)
                recovered = read(directory / 'complete.json')
                assert recovered['cleanup_complete'] and recovered['returncode'] == 125
                assert recovered['owner_exited'] and recovered['guardian_exited']
                assert recovered['reason'].startswith('job-recovered-')
            else:
                assert result['returncode'] != 0 and not result['cleanup_incomplete']
        if not (mode == 'guardian-kill' and os.name == 'nt'):
            lifetime.ensure_previous_checks(timeout=5)
    finally:
        if directory and record:
            if os.name == 'nt':
                from isabelle_backend.process_windows import Job
                try:
                    job = Job(record['job'], existing=True)
                except FileNotFoundError:
                    job = None
                if job:
                    try:
                        job.terminate()
                    finally:
                        job.close()
            else:
                lifetime._linux_empty(record, stop=True)
        if client.poll() is None:
            client.kill()
            client.wait(timeout=10)
        for process in owners:
            until(process.exited, 15)
            process.close()


@pytest.mark.parametrize('timeout', [0, -1, float('inf'), float('nan')])
def test_bad_timeout_rejected_before_launch(tmp_path, timeout):
    with pytest.raises(ValueError):
        lifetime.run_contained_process(['missing'], cwd=tmp_path, timeout_seconds=timeout)


def test_prelaunch_cancel_has_no_process_record(tmp_path, monkeypatch):
    monkeypatch.setenv('QCP_ISABELLE_PROCESS_DIRECTORY', str(tmp_path / 'runtime'))
    control = tmp_path / 'control.json'
    control.write_text('{"status":"paused"}')
    monkeypatch.setenv('QCP_CONTROLLER_CONTROL_SIGNAL', str(control))
    with pytest.raises(lifetime.ProcessCancelled):
        lifetime.run_contained_process(['missing'], cwd=tmp_path, timeout_seconds=1)
    assert not (tmp_path / 'runtime').exists()


def test_missing_job_is_not_completion_evidence(tmp_path, monkeypatch):
    monkeypatch.setenv('QCP_ISABELLE_PROCESS_DIRECTORY', str(tmp_path / 'runtime'))
    directory = lifetime.process_directory() / ('a' * 32)
    directory.mkdir()
    lifetime._save(directory / 'record.json', {'id': directory.name, 'heap_guard': True, 'platform': 'windows'})
    with pytest.raises(lifetime.ContainmentError, match='no new build'):
        lifetime.ensure_previous_checks(timeout=.01)


@pytest.mark.skipif(os.name != 'nt', reason='Windows Job recovery')
@pytest.mark.parametrize('condition', ['destroyed', 'empty', 'active', 'owner-live', 'guardian-live',
                                      'foreign-session', 'legacy-session', 'missing-token',
                                      'missing-ready', 'denied'])
def test_windows_recovery_requires_complete_exit_evidence(tmp_path, monkeypatch, condition):
    from isabelle_backend import process_windows as windows
    key = 'b' * 32
    record = dict(id=key, job='Local\\QCP_Isabelle_' + key, windows_session_id=1,
                  owner_pid=111, owner_token='100')
    ready = dict(id=key, guardian_pid=222, guardian_token='200')
    monkeypatch.setattr(windows, 'session_id', lambda: 1)
    if condition == 'foreign-session':
        record['windows_session_id'] = 2
    if condition == 'legacy-session':
        del record['windows_session_id']
    if condition == 'missing-token':
        del ready['guardian_token']
    if condition != 'missing-ready':
        lifetime._save(tmp_path / 'ready.json', ready)
    checked = []
    def exited(pid, token):
        checked.append((pid, token))
        return not ((pid == 111 and condition == 'owner-live') or
                    (pid == 222 and condition == 'guardian-live'))
    monkeypatch.setattr(windows, 'process_exited', exited)
    closed = []
    class Probe:
        def __init__(self, name, *, existing):
            assert existing and name == record['job']
            if condition == 'destroyed':
                raise FileNotFoundError('missing')
            if condition == 'denied':
                raise PermissionError('denied')
        def active(self):
            return 1 if condition == 'active' else 0
        def close(self):
            closed.append(True)
    monkeypatch.setattr(windows, 'Job', Probe)
    if condition == 'denied':
        with pytest.raises(PermissionError):
            lifetime._windows_recovery(tmp_path, record)
    else:
        result = lifetime._windows_recovery(tmp_path, record)
        assert (result is not None) == (condition in ('destroyed', 'empty'))
    if condition in ('empty', 'active'):
        assert closed == [True]
    if condition in ('destroyed', 'empty', 'active', 'denied'):
        assert checked == [(111, '100'), (222, '200')]


@pytest.mark.skipif(os.name != 'nt', reason='Windows process identities')
def test_windows_exit_probe_does_not_confuse_pid_reuse_or_denial(monkeypatch):
    import ctypes as C
    from isabelle_backend import process_windows as windows
    closed = []
    monkeypatch.setattr(windows, '_open_process', lambda *a: 123)
    monkeypatch.setattr(windows, '_creation', lambda h: 'new-instance')
    monkeypatch.setattr(windows, '_wait', lambda *a: 258)
    monkeypatch.setattr(windows, '_close', lambda h: closed.append(h))
    assert windows.process_exited(111, 'old-instance')
    assert not windows.process_exited(111, 'new-instance')
    assert not windows.process_exited(111)
    assert closed == [123, 123, 123]
    monkeypatch.setattr(windows, '_open_process', lambda *a: 0)
    C.set_last_error(87)
    assert windows.process_exited(111, 'old-instance')
    C.set_last_error(5)
    with pytest.raises(OSError):
        windows.process_exited(111, 'old-instance')


@pytest.mark.skipif(os.name != 'nt', reason='Windows nested Job recovery')
def test_nested_guardian_crash_recovers_without_accepting_the_check(tmp_path, monkeypatch):
    runtime = tmp_path / 'runtime'
    monkeypatch.setenv('QCP_ISABELLE_PROCESS_DIRECTORY', str(runtime))
    log = (tmp_path / 'client.log').open('wb')
    client = subprocess.Popen([sys.executable, str(FIXTURE), 'client', str(tmp_path),
                               'nested-guardian-kill'], stdout=log, stderr=log)
    leaf = guardian = None
    records = []
    try:
        until(lambda: (tmp_path / 'inner/leaf.json').exists(), 45)
        records = sorted((read(p) for p in runtime.glob('*/record.json')),
                         key=lambda record: record['registered_at'])
        assert len(records) == 2
        outer, inner = records
        outer_ready = read(runtime / outer['id'] / 'ready.json')
        until(lambda: (runtime / inner['id'] / 'ready.json').exists())
        leaf = owner(read(tmp_path / 'inner/leaf.json')['pid'])
        guardian = owner(outer_ready['guardian_pid'])
        assert guardian.token == outer_ready['guardian_token']
        kill_exact(guardian)
        until(leaf.exited, 30)
        client.wait(timeout=35)
        result = read(tmp_path / 'result.json')
        assert result['returncode'] != 0
        assert not (runtime / inner['id'] / 'complete.json').exists()
        lifetime.ensure_previous_checks(timeout=5)
        recovered = read(runtime / inner['id'] / 'complete.json')
        assert recovered['cleanup_complete'] and recovered['returncode'] == 125
        assert recovered['reason'].startswith('job-recovered-')
    finally:
        from isabelle_backend.process_windows import Job
        for record in records:
            try:
                job = Job(record['job'], existing=True)
            except FileNotFoundError:
                continue
            try:
                job.terminate()
            finally:
                job.close()
        if client.poll() is None:
            client.kill()
            client.wait(timeout=10)
        for handle in (leaf, guardian):
            if handle:
                until(handle.exited, 15)
                handle.close()
        log.close()


def test_unavailable_linux_tools_fail_closed(monkeypatch):
    monkeypatch.setattr(lifetime.shutil, 'which', lambda name: None)
    with pytest.raises(lifetime.ContainmentError, match='no process-group-only fallback'):
        lifetime._systemd_tools('user')


def test_linux_service_is_not_a_scope_or_detached_background_job(monkeypatch):
    monkeypatch.setattr(lifetime, '_systemd_tools', lambda mode: ('/bin/systemd-run', '/bin/systemctl'))
    argv = lifetime.linux_command({'systemd_mode':'user','unit':'qcp-isabelle-'+'a'*32+'.service'}, ['python', 'service.py'], 12)
    for option in ('--user','--wait','--pipe','--collect','--no-ask-password',
                   '--property=KillMode=control-group','--property=SendSIGKILL=yes',
                   '--property=RuntimeMaxSec=27'):
        assert option in argv
    assert '--scope' not in argv and argv[-2:] == ['python', 'service.py']


@pytest.mark.skipif(os.name == 'nt' or not manager_available(), reason='requires a real Linux service manager')
def test_failed_service_launcher_is_a_tooling_failure(tmp_path, monkeypatch):
    monkeypatch.setenv('QCP_ISABELLE_PROCESS_DIRECTORY', str(tmp_path / 'runtime'))
    actual_tools = lifetime._systemd_tools(os.environ.get('QCP_ISABELLE_SYSTEMD_MODE', 'user'))
    rejected = tmp_path / 'reject-service'
    rejected.write_text('#!/bin/sh\nexit 1\n', encoding='utf-8')
    rejected.chmod(0o700)
    monkeypatch.setattr(lifetime, '_systemd_tools', lambda mode: (str(rejected), actual_tools[1]))
    marker = tmp_path / 'must-not-run'
    result = lifetime.run_contained_process([sys.executable, '-c',
        'from pathlib import Path; Path(' + repr(str(marker)) + ').touch()'], cwd=tmp_path, timeout_seconds=5)
    assert result.returncode == 125 and not result.cleanup_incomplete
    assert not marker.exists()


def test_cleanup_gate_prevents_tool_start(tmp_path, monkeypatch):
    from contextlib import contextmanager
    from isabelle_backend import build_resources as resources
    @contextmanager
    def locked(*args, **kwargs):
        yield {}
    def unconfirmed(**kwargs):
        raise lifetime.ContainmentError('cleanup unconfirmed')
    monkeypatch.setattr(resources, 'fifo_lock', locked)
    monkeypatch.setattr(lifetime, 'ensure_previous_checks', unconfirmed)
    monkeypatch.setattr(lifetime, 'run_contained_process', lambda *a, **k: pytest.fail('build started without cleanup evidence'))
    with pytest.raises(lifetime.ContainmentError, match='cleanup unconfirmed'):
        resources.contained(['check'], cwd=tmp_path, timeout=1,
                            scope=dict(store='heap', access='write', slots=[0, 1], output='private'))


def test_systemd_inspection_connection_error_is_not_empty(monkeypatch):
    monkeypatch.setattr(lifetime, '_systemctl', lambda *a: subprocess.CompletedProcess([], 1, '', 'Failed to connect to bus'))
    with pytest.raises(lifetime.ContainmentError):
        lifetime._linux_empty({'unit':'qcp-isabelle-'+'a'*32+'.service'})


def test_private_registry_rejects_link(tmp_path, monkeypatch):
    monkeypatch.setenv('QCP_ISABELLE_PROCESS_DIRECTORY', str(tmp_path / 'runtime'))
    lifetime.process_directory()
    (tmp_path / 'outside').mkdir()
    link = tmp_path / 'runtime' / ('a' * 32)
    try:
        link.symlink_to(tmp_path / 'outside', target_is_directory=True)
    except OSError:
        pytest.skip('symlink privilege unavailable')
    with pytest.raises(ValueError, match='link'):
        lifetime.ensure_previous_checks()
