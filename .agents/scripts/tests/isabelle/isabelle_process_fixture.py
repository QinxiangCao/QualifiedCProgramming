"""Subprocess-only fixtures for the Isabelle lifetime-management tests."""
import json
import os
from pathlib import Path
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'vc-proving'))
from atomic_file import atomic_write_text


def save(path, value):
    atomic_write_text(path, json.dumps(value))


def main():
    role, raw, mode = sys.argv[1:4]
    directory = Path(raw)
    if role == 'leaf':
        if os.name != 'nt':
            import signal
            signal.signal(signal.SIGTERM, signal.SIG_IGN)
        save(directory / 'leaf.json', {'pid': os.getpid()})
        time.sleep(300)
    elif role == 'tree':
        options = {'creationflags': subprocess.DETACHED_PROCESS | subprocess.CREATE_NEW_PROCESS_GROUP} if os.name == 'nt' else {'start_new_session': True}
        subprocess.Popen([sys.executable, __file__, 'leaf', raw, mode], close_fds=True, **options)
        save(directory / 'tree.json', {'pid': os.getpid()})
        print('process fixture output: 中文 ' + os.environ.get('QCP_FIXTURE_VALUE', ''), flush=True)
        if mode == 'normal':
            deadline = time.monotonic() + 20
            while not (directory / 'leaf.json').exists():
                if time.monotonic() >= deadline:
                    raise TimeoutError('fixture leaf did not start')
                time.sleep(.02)
            time.sleep(.2)
        else:
            time.sleep(300)
    elif role == 'client':
        from isabelle_backend.process import run_contained_process
        from process_adapter import ProcessCancelled
        save(directory / 'client.json', {'pid': os.getpid()})
        try:
            target = 'nested' if mode == 'nested-guardian-kill' else 'tree'
            result = run_contained_process([sys.executable, __file__, target, raw, mode], cwd=directory,
                timeout_seconds=3 if mode == 'timeout' else 60, heap_guard=True)
            save(directory / 'result.json', result.__dict__)
        except ProcessCancelled as error:
            save(directory / 'result.json', {'returncode': 130, 'cancelled': True, 'message': str(error)})
    elif role == 'nested':
        from isabelle_backend.process import run_contained_process
        inner = directory / 'inner'
        inner.mkdir()
        result = run_contained_process([sys.executable, __file__, 'tree', str(inner), mode],
                                       cwd=inner, timeout_seconds=60, heap_guard=True)
        save(directory / 'nested-result.json', result.__dict__)
    else:
        raise ValueError(role)


if __name__ == '__main__':
    main()
