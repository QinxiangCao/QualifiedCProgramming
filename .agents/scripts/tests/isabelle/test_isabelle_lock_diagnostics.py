"""Lock metadata explains waiting but never authorizes lock removal or takeover."""
import json
from pathlib import Path
import sys
import threading
import time

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'vc-proving'))
from isabelle_backend import tooling as tooling
def test_metadata_is_scoped_and_removed_on_release(tmp_path, monkeypatch):
    monkeypatch.setattr(tooling.tempfile, 'gettempdir', lambda: str(tmp_path))
    monkeypatch.setattr(sys, 'argv', ['controller.py', 'check-proof', '--run', 'run', '--group', 'group',
                                     '--target-kind', 'group-check', '--secret', 'not-diagnostic'])
    owner = tmp_path / 'qcp-isabelle-parent-build/holder.json'
    with tooling.parent_build_lock(tmp_path):
        info = json.loads(owner.read_text())
        assert info['run'] == 'run' and info['group'] == 'group'
        assert info['target-kind'] == 'group-check'
        assert 'secret' not in str(info)
    assert not owner.exists()
    assert owner.with_name('controller.lock').exists()


def test_wait_reports_holder_without_stealing_lock(tmp_path, monkeypatch, capsys):
    monkeypatch.setattr(tooling.tempfile, 'gettempdir', lambda: str(tmp_path))
    monkeypatch.setattr(tooling, '_LOCK_PROGRESS_INTERVAL', 0.01)
    acquired = []
    errors = []

    def waiter():
        try:
            with tooling.parent_build_lock(tmp_path / 'other', timeout=3):
                acquired.append(True)
        except BaseException as error:
            errors.append(error)

    with tooling.parent_build_lock(tmp_path):
        thread = threading.Thread(target=waiter)
        thread.start()
        time.sleep(0.25)
        assert not acquired
    thread.join(timeout=3)
    assert not thread.is_alive() and not errors and acquired == [True]
    assert 'Isabelle shared lock wait:' in capsys.readouterr().err


def test_old_metadata_does_not_expire_live_os_lock(tmp_path, monkeypatch):
    monkeypatch.setattr(tooling.tempfile, 'gettempdir', lambda: str(tmp_path))
    with tooling.parent_build_lock(tmp_path):
        owner = tmp_path / 'qcp-isabelle-parent-build/holder.json'
        value = json.loads(owner.read_text())
        value['acquired_at'] = 0
        owner.write_text(json.dumps(value))
        with pytest.raises(TimeoutError):
            with tooling.parent_build_lock(tmp_path, timeout=0.05):
                pytest.fail('live lock was bypassed')
