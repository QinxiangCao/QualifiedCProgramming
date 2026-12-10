"""Isabelle heap-store read permits, exclusive preparation and execution slots."""
from contextlib import contextmanager, ExitStack
import hashlib
import json
import os
from pathlib import Path
import tempfile
import time

from isabelle_backend.locks import check_stop, fifo_lock, safe_path, try_lock, unlock


def concurrency():
    value = os.environ.get('QCP_ISABELLE_CHECK_JOBS', '2')
    if value not in ('1', '2'):
        raise ValueError('QCP_ISABELLE_CHECK_JOBS must be 1 or 2')
    return int(value)


def store_key(identity):
    """Use resolved storage identity, not the project or selected session."""
    storage = {name: identity[name] for name in ('user', 'ml') if name in identity}
    return hashlib.sha256(json.dumps(storage, sort_keys=True).encode()).hexdigest()


def conflicts(previous, requested):
    # Missing scope is the older whole-build protocol, not a free slot.
    if not previous or not requested:
        return True
    if previous.get('output') and previous.get('output') == requested.get('output'):
        return True
    if previous['store'] != requested['store']:
        return False
    return (previous['access'] == 'write' or requested['access'] == 'write'
            or bool(set(previous['slots']) & set(requested['slots'])))


@contextmanager
def permit(identity, *, write=False, output=None, timeout=1800):
    """Two physical slots; writers and serial readers reserve both.

    FIFO gate admission prevents an arriving reader from bypassing a writer.
    Slot locks survive the gate, but never replace process cleanup evidence.
    """
    key = store_key(identity)
    base = safe_path(Path(identity['user']) / '.qcp-checks' / key)
    base.mkdir(parents=True, exist_ok=True)
    deadline = time.monotonic() + timeout
    handles = []
    slots = []
    try:
        with fifo_lock(base / 'gate.lock', timeout=timeout) as admission:
            required = 2 if write or concurrency() == 1 else 1
            while len(handles) < required:
                check_stop()
                if time.monotonic() >= deadline:
                    raise TimeoutError('Isabelle heap permit exceeded queue budget')
                for slot in range(2):
                    if slot in slots:
                        continue
                    handle = try_lock(base / ('reader-' + str(slot) + '.lock'))
                    if handle is not None:
                        handles.append(handle)
                        slots.append(slot)
                        if len(handles) == required:
                            break
                if len(handles) < required:
                    time.sleep(0.05)
        ledger = safe_path(base / 'active')
        ledger.mkdir(exist_ok=True)
        yield dict(store=key, access='write' if write else 'read', slots=slots,
                   ledger_directory=str(ledger),
                   output=str(Path(output).resolve()) if output else '', ticket=admission['ticket'])
    finally:
        for handle in reversed(handles):
            unlock(handle)


def contained(argv, *, cwd, timeout, scope, environment=None, queue_timeout=None):
    """Register under the legacy lock before allowing older checks to enter."""
    from isabelle_backend.process import ensure_previous_checks, run_contained_process
    legacy = Path(tempfile.gettempdir()) / 'qcp-isabelle-parent-build/controller.lock'
    started = time.monotonic()
    with ExitStack() as stack:
        stack.enter_context(fifo_lock(legacy, timeout=timeout if queue_timeout is None else queue_timeout))
        acquired = time.monotonic()
        ensure_previous_checks(resource_scope=scope)
        validated = time.monotonic()
        result = run_contained_process(argv, cwd=cwd, timeout_seconds=timeout,
            environment=environment, heap_guard=True, resource_scope=scope,
            on_registered=stack.close)
        result.containment.update(registration_queue_seconds=acquired-started,
                                  cleanup_validation_seconds=validated-acquired)
        return result


@contextmanager
def read_access(identity, *, output, timeout=1800):
    """A synchronous metadata reader has no detached process to register."""
    from isabelle_backend.process import ensure_previous_checks
    legacy = Path(tempfile.gettempdir()) / 'qcp-isabelle-parent-build/controller.lock'
    with permit(identity, output=output, timeout=timeout) as scope:
        with fifo_lock(legacy, timeout=timeout):
            ensure_previous_checks(resource_scope=scope)
        yield scope
