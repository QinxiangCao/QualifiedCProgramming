"""Isabelle-only file locks and FIFO admission to the existing heap lock."""
from __future__ import annotations

import errno
import math
import os
from pathlib import Path
import re
import time
import uuid
from contextlib import contextmanager


def check_stop():
    from process_adapter import CONTROL_SIGNAL_ENV, ProcessCancelled, control_signal_requests_stop
    signal = os.environ.get(CONTROL_SIGNAL_ENV)
    if signal and control_signal_requests_stop(Path(signal)):
        raise ProcessCancelled("Isabelle lock wait cancelled")


def safe_path(path):
    path = Path(path).absolute()
    for part in (path, *path.parents):
        if part.is_symlink() or part.is_junction():
            raise ValueError("Isabelle lock path must not contain a link: " + str(part))
    return path


def try_lock(path):
    path = safe_path(path)
    if path.exists() and not path.is_file():
        raise ValueError("Isabelle lock must be a regular file")
    handle = path.open("a+b")
    try:
        if os.fstat(handle.fileno()).st_size == 0:
            handle.write(b"0")
            handle.flush()
        handle.seek(0)
        if os.name == "nt":
            import msvcrt
            msvcrt.locking(handle.fileno(), msvcrt.LK_NBLCK, 1)
        else:
            import fcntl
            fcntl.flock(handle.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        return handle
    except OSError as error:
        handle.close()
        if error.errno in (errno.EACCES, errno.EAGAIN, errno.EDEADLK):
            return None
        raise
    except BaseException:
        handle.close()
        raise


def unlock(handle):
    try:
        handle.seek(0)
        if os.name == "nt":
            import msvcrt
            msvcrt.locking(handle.fileno(), msvcrt.LK_UNLCK, 1)
        else:
            import fcntl
            fcntl.flock(handle.fileno(), fcntl.LOCK_UN)
    finally:
        handle.close()


@contextmanager
def file_mutex(path, *, timeout=1800, cancellable=True):
    if not math.isfinite(timeout) or timeout < 0:
        raise ValueError("lock timeout must be finite and non-negative")
    path = safe_path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    deadline = time.monotonic() + timeout
    handle = None
    while handle is None:
        if cancellable:
            check_stop()
        if time.monotonic() >= deadline:
            raise TimeoutError("Isabelle lock wait exceeded queue budget")
        handle = try_lock(path)
        if handle is None:
            time.sleep(min(0.05, max(0, deadline - time.monotonic())))
    try:
        yield
    finally:
        unlock(handle)


_REQUEST = re.compile(r"[0-9]{20}-[0-9a-f]{32}\.lock")


def live_requests(directory, own):
    live = []
    for path in sorted(directory.iterdir()):
        safe_path(path)
        if not path.is_file() or not _REQUEST.fullmatch(path.name):
            raise ValueError("unexpected Isabelle queue entry: " + path.name)
        if path == own:
            live.append(path)
            continue
        probe = try_lock(path)
        if probe is None:
            live.append(path)
        else:
            # Registration/removal holds the guard. No living request can be
            # between creating its file and acquiring its lifetime lock here.
            unlock(probe)
            path.unlink()
    return live


@contextmanager
def fifo_lock(lock, *, timeout=1800, on_wait=None):
    """FIFO among this protocol's registered requests; never bypass legacy lock."""
    if not math.isfinite(timeout) or timeout < 0:
        raise ValueError("queue timeout must be finite and non-negative")
    lock = safe_path(lock)
    lock.parent.mkdir(parents=True, exist_ok=True)
    requests = safe_path(lock.parent / "requests-v1")
    requests.mkdir(exist_ok=True)
    guard = lock.parent / "queue-v1.lock"
    counter = safe_path(lock.parent / "queue-v1.counter")
    start = time.monotonic()
    deadline = start + timeout
    own = lifetime = acquired = None
    try:
        with file_mutex(guard, timeout=max(0, deadline - time.monotonic())):
            value = counter.read_text(encoding="ascii") if counter.exists() else "0"
            if not re.fullmatch(r"[0-9]+", value) or len(value) > 20:
                raise ValueError("invalid Isabelle queue counter")
            existing = live_requests(requests, None)
            if existing and int(existing[-1].name[:20]) > int(value):
                raise ValueError("Isabelle queue counter precedes a live request")
            ticket = int(value) + 1
            if ticket >= 10 ** 20:
                raise ValueError("Isabelle queue counter exhausted")
            from atomic_file import atomic_write_text
            atomic_write_text(counter, str(ticket))
            own = requests / (f"{ticket:020d}-" + uuid.uuid4().hex + ".lock")
            lifetime = try_lock(own)
            if lifetime is None:
                raise RuntimeError("new Isabelle queue request is already locked")
        while acquired is None:
            check_stop()
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                raise TimeoutError("Isabelle build queue exceeded queue budget")
            with file_mutex(guard, timeout=remaining):
                entries = live_requests(requests, own)
                if entries and entries[0] == own:
                    acquired = try_lock(lock)
            if acquired is None:
                if on_wait:
                    on_wait(time.monotonic() - start)
                time.sleep(min(0.05, max(0, deadline - time.monotonic())))
        check_stop()
        yield {"queue_seconds": time.monotonic() - start, "ticket": ticket}
    finally:
        if acquired is not None:
            unlock(acquired)
        if lifetime is not None:
            unlock(lifetime)
        if own is not None:
            # A bounded cleanup may leave an unlocked request behind; the next
            # waiter removes it by its released OS lock, never by PID or age.
            try:
                with file_mutex(guard, timeout=1, cancellable=False):
                    safe_path(own).unlink(missing_ok=True)
            except (OSError, TimeoutError):
                pass
