"""Windows Job Object primitives for Isabelle-owned commands only."""
from __future__ import annotations

import ctypes as C
from ctypes import wintypes as W
import os
from pathlib import Path
import subprocess
import time

K = C.WinDLL("kernel32", use_last_error=True)
SIZE = C.c_size_t


class Startup(C.Structure):
    _fields_ = [("cb", W.DWORD), ("reserved", W.LPWSTR), ("desktop", W.LPWSTR), ("title", W.LPWSTR),
                ("x", W.DWORD), ("y", W.DWORD), ("xs", W.DWORD), ("ys", W.DWORD),
                ("xc", W.DWORD), ("yc", W.DWORD), ("fill", W.DWORD), ("flags", W.DWORD),
                ("show", W.WORD), ("reserved_size", W.WORD), ("reserved_ptr", C.c_void_p),
                ("stdin", W.HANDLE), ("stdout", W.HANDLE), ("stderr", W.HANDLE)]


class StartupEx(C.Structure):
    _fields_ = [("startup", Startup), ("attributes", C.c_void_p)]


class ProcessInfo(C.Structure):
    _fields_ = [("process", W.HANDLE), ("thread", W.HANDLE), ("pid", W.DWORD), ("tid", W.DWORD)]


class BasicLimits(C.Structure):
    _fields_ = [("process_time", C.c_longlong), ("job_time", C.c_longlong), ("flags", W.DWORD),
                ("min_ws", SIZE), ("max_ws", SIZE), ("active_limit", W.DWORD), ("affinity", SIZE),
                ("priority", W.DWORD), ("scheduling", W.DWORD)]


class IO(C.Structure):
    _fields_ = [(name, C.c_ulonglong) for name in
                ("read_ops", "write_ops", "other_ops", "read_bytes", "write_bytes", "other_bytes")]


class Limits(C.Structure):
    _fields_ = [("basic", BasicLimits), ("io", IO), ("process_memory", SIZE), ("job_memory", SIZE),
                ("peak_process", SIZE), ("peak_job", SIZE)]


class Accounting(C.Structure):
    _fields_ = [("user", C.c_longlong), ("kernel", C.c_longlong), ("period_user", C.c_longlong),
                ("period_kernel", C.c_longlong), ("faults", W.DWORD), ("total", W.DWORD),
                ("active", W.DWORD), ("terminated", W.DWORD)]


def _api(name, arguments, result=W.BOOL):
    function = getattr(K, name)
    function.argtypes, function.restype = arguments, result
    return function


_create_job = _api("CreateJobObjectW", [C.c_void_p, W.LPCWSTR], W.HANDLE)
_open_job = _api("OpenJobObjectW", [W.DWORD, W.BOOL, W.LPCWSTR], W.HANDLE)
_set_job = _api("SetInformationJobObject", [W.HANDLE, C.c_int, C.c_void_p, W.DWORD])
_query_job = _api("QueryInformationJobObject", [W.HANDLE, C.c_int, C.c_void_p, W.DWORD, C.c_void_p])
_terminate_job = _api("TerminateJobObject", [W.HANDLE, W.UINT])
_init_attributes = _api("InitializeProcThreadAttributeList", [C.c_void_p, W.DWORD, W.DWORD, C.POINTER(SIZE)])
_update_attributes = _api("UpdateProcThreadAttribute", [C.c_void_p, W.DWORD, SIZE, C.c_void_p, SIZE, C.c_void_p, C.c_void_p])
_delete_attributes = _api("DeleteProcThreadAttributeList", [C.c_void_p], None)
_create_process = _api("CreateProcessW", [W.LPCWSTR, W.LPWSTR, C.c_void_p, C.c_void_p, W.BOOL,
                                        W.DWORD, C.c_void_p, W.LPCWSTR, C.c_void_p, C.POINTER(ProcessInfo)])
_open_process = _api("OpenProcess", [W.DWORD, W.BOOL, W.DWORD], W.HANDLE)
_close = _api("CloseHandle", [W.HANDLE])
_wait = _api("WaitForSingleObject", [W.HANDLE, W.DWORD], W.DWORD)
_exit_code = _api("GetExitCodeProcess", [W.HANDLE, C.POINTER(W.DWORD)])
_process_times = _api("GetProcessTimes", [W.HANDLE, C.c_void_p, C.c_void_p, C.c_void_p, C.c_void_p])
_is_in_job = _api("IsProcessInJob", [W.HANDLE, W.HANDLE, C.POINTER(W.BOOL)])
_session_id = _api("ProcessIdToSessionId", [W.DWORD, C.POINTER(W.DWORD)])


def session_id():
    value = W.DWORD()
    _ok(_session_id(os.getpid(), C.byref(value)))
    return value.value


def process_exited(pid, token=None):
    """Check the original process, never infer exit from access denial."""
    if type(pid) is not int or pid <= 0:
        raise ValueError("Invalid Isabelle process identity")
    handle = _open_process(0x100000 | 0x1000, False, pid)
    if not handle:
        error = C.get_last_error()
        if error == 87:  # ERROR_INVALID_PARAMETER: this PID does not exist.
            return True
        raise C.WinError(error)
    try:
        if token is not None and _creation(handle) != token:
            return True  # The original process exited; do not touch its replacement.
        state = _wait(handle, 0)
        if state not in (0, 258):
            raise C.WinError(C.get_last_error())
        return state == 0
    finally:
        _close(handle)


def _ok(value):
    if not value:
        raise C.WinError(C.get_last_error())
    return value


def _creation(handle):
    values = [C.c_ulonglong() for _ in range(4)]
    _ok(_process_times(handle, *(C.byref(v) for v in values)))
    return str(values[0].value)


class Owner:
    """A process handle, checked against its creation time to exclude PID reuse."""

    def __init__(self, pid, token=None):
        self.handle = _ok(_open_process(0x100000 | 0x1000, False, pid))
        try:
            self.token = _creation(self.handle)
            if token is not None and self.token != token:
                raise RuntimeError("Isabelle command owner identity changed")
        except BaseException:
            self.close()
            raise

    def exited(self):
        state = _wait(self.handle, 0)
        if state not in (0, 258):
            raise C.WinError(C.get_last_error())
        return state == 0

    def close(self):
        if self.handle:
            _close(self.handle)
            self.handle = None


class Job:
    def __init__(self, name, *, existing=False):
        self.handle = None
        if existing:
            value = _open_job(4 | 8, False, name)
            if not value and C.get_last_error() == 2:
                raise FileNotFoundError("Named Isabelle Job is unavailable; absence is not an exit certificate")
            self.handle = _ok(value)
        else:
            C.set_last_error(0)
            self.handle = _ok(_create_job(None, name))
            if C.get_last_error() == 183:
                self.close()
                raise RuntimeError("Isabelle Job identity already exists")
            limits = Limits()
            limits.basic.flags = 0x2000  # JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE; no breakaway flags.
            try:
                _ok(_set_job(self.handle, 9, C.byref(limits), C.sizeof(limits)))
            except BaseException:
                self.close()
                raise

    def active(self):
        value = Accounting()
        _ok(_query_job(self.handle, 1, C.byref(value), C.sizeof(value), None))
        return value.active

    def members(self):
        """A point-in-time diagnostic list, not a substitute for active()==0."""
        buffer = C.create_string_buffer(65536)
        _ok(_query_job(self.handle, 3, buffer, len(buffer), None))
        count = W.DWORD.from_buffer(buffer, 4).value
        return [SIZE.from_buffer(buffer, 8 + index * C.sizeof(SIZE)).value for index in range(count)]

    def launch(self, argv, cwd, stdout, stderr):
        """Assign at CreateProcess time; inherit only the three standard handles."""
        import msvcrt
        size = SIZE()
        _init_attributes(None, 2, 0, C.byref(size))
        attributes = C.create_string_buffer(size.value)
        _ok(_init_attributes(attributes, 2, 0, C.byref(size)))
        jobs = (W.HANDLE * 1)(self.handle)
        try:
            _ok(_update_attributes(attributes, 0, 0x2000D, jobs, C.sizeof(jobs), None, None))
            with open(os.devnull, "rb") as stdin:
                files = (stdin, stdout, stderr)
                handles = (W.HANDLE * 3)(*(msvcrt.get_osfhandle(f.fileno()) for f in files))
                for file in files:
                    os.set_handle_inheritable(msvcrt.get_osfhandle(file.fileno()), True)
                try:
                    _ok(_update_attributes(attributes, 0, 0x20002, handles, C.sizeof(handles), None, None))
                    startup = StartupEx()
                    startup.startup.cb = C.sizeof(startup)
                    startup.startup.flags = 0x100  # STARTF_USESTDHANDLES
                    startup.startup.stdin, startup.startup.stdout, startup.startup.stderr = handles
                    startup.attributes = C.addressof(attributes)
                    process = ProcessInfo()
                    command = C.create_unicode_buffer(subprocess.list2cmdline(argv))
                    _ok(_create_process(None, command, None, None, True, 0x80000 | 0x8000000,
                                        None, str(Path(cwd)), C.byref(startup), C.byref(process)))
                    _close(process.thread)
                    member = W.BOOL()
                    try:
                        _ok(_is_in_job(process.process, self.handle, C.byref(member)))
                        if not member.value:
                            raise RuntimeError("Isabelle command was not assigned to its Job")
                    except BaseException:
                        self.terminate()
                        _close(process.process)
                        raise
                    return Process(process.process, process.pid)
                finally:
                    for file in files:
                        os.set_handle_inheritable(msvcrt.get_osfhandle(file.fileno()), False)
        finally:
            _delete_attributes(attributes)

    def terminate(self, timeout=15):
        _ok(_terminate_job(self.handle, 137))
        deadline = time.monotonic() + timeout
        while self.active():
            if time.monotonic() >= deadline:
                raise TimeoutError("Isabelle Job still contains active processes")
            time.sleep(0.05)

    def close(self):
        if self.handle:
            _close(self.handle)
            self.handle = None


class Process:
    def __init__(self, handle, pid):
        self.handle, self.pid = handle, pid

    def poll(self):
        state = _wait(self.handle, 0)
        if state == 258:
            return None
        if state != 0:
            raise C.WinError(C.get_last_error())
        code = W.DWORD()
        _ok(_exit_code(self.handle, C.byref(code)))
        return code.value

    def close(self):
        if self.handle:
            _close(self.handle)
            self.handle = None
