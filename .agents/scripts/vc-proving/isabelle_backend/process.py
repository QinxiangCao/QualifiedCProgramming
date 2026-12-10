"""Isabelle-only command lifetime management: Windows Jobs and systemd services.

No public process adapter is modified. Regular-file logs avoid pipe readers
outliving a cancelled check. Persistent records gate subsequent heap checks.
"""
from __future__ import annotations

from dataclasses import dataclass, field
import json
import math
import os
from pathlib import Path
import re
import select
import shutil
import stat
import subprocess
import sys
import tempfile
import time
import uuid

if __name__ == "__main__" and not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from atomic_file import atomic_write_text
from isabelle_backend.locks import safe_path
from process_adapter import CONTROL_SIGNAL_ENV, ProcessCancelled, control_signal_requests_stop

CLEANUP_SECONDS = 15.0
_ID = re.compile(r"[0-9a-f]{32}")


class ContainmentError(RuntimeError):
    pass


@dataclass(frozen=True)
class Result:
    returncode: int
    stdout: str
    stderr: str
    cleanup_incomplete: bool = False
    cancelled: bool = False
    containment: dict = field(default_factory=dict)


def _save(path, value):
    atomic_write_text(Path(path), json.dumps(value, indent=2) + "\n")


def _read(path):
    return json.loads(Path(path).read_text(encoding="utf-8"))


def process_directory():
    raw = os.environ.get("QCP_ISABELLE_PROCESS_DIRECTORY")
    directory = safe_path(Path(raw) if raw else Path(tempfile.gettempdir()) / "qcp-isabelle-processes-v1")
    directory.mkdir(mode=0o700, parents=True, exist_ok=True)
    if os.name != "nt" and directory.stat().st_mode & 0o077:
        raise ContainmentError("Isabelle process directory must be private (mode 0700): " + str(directory))
    if os.name != "nt" and directory.stat().st_uid != os.getuid():
        raise ContainmentError("Isabelle process directory must belong to the current user")
    return directory


def legacy_process_directory():
    """An overridden log directory must not hide this user's older records."""
    directory = safe_path(Path(tempfile.gettempdir()) / 'qcp-isabelle-processes-v1')
    if not directory.exists():
        return None
    if not directory.is_dir():
        raise ContainmentError('Legacy Isabelle process registry is not a directory')
    if os.name != 'nt':
        if directory.stat().st_uid != os.getuid():
            return None  # The private default of another user is not ours.
        if directory.stat().st_mode & 0o077:
            raise ContainmentError('Legacy Isabelle process registry must be private')
    return directory


def _linux_token(pid):
    # comm can contain spaces and parentheses; fields after its final ')' start
    # at stat field 3, so field 22 is at index 19 in this suffix.
    text = Path(f"/proc/{pid}/stat").read_text(encoding="utf-8")
    return text.rsplit(")", 1)[1].split()[19]


class LinuxOwner:
    def __init__(self, pid, token):
        self.fd = None
        if not hasattr(os, "pidfd_open"):
            raise ContainmentError("Linux Isabelle checks require pidfd_open support")
        self.fd = os.pidfd_open(pid)
        try:
            if _linux_token(pid) != token:
                raise ContainmentError("Isabelle owner PID was reused")
        except BaseException:
            self.close()
            raise

    def exited(self):
        return bool(select.select([self.fd], [], [], 0)[0])

    def close(self):
        if self.fd is not None:
            os.close(self.fd)
            self.fd = None


def _owner(pid, token):
    if os.name == "nt":
        from isabelle_backend.process_windows import Owner
        return Owner(pid, token)
    return LinuxOwner(pid, token)


def _own_token():
    if os.name == "nt":
        from isabelle_backend.process_windows import Owner
        owner = Owner(os.getpid())
        try:
            return owner.token
        finally:
            owner.close()
    if sys.platform != "linux":
        raise ContainmentError("Isabelle process containment supports Windows and Linux only")
    return _linux_token(os.getpid())


def _systemd_tools(mode):
    if mode not in ("user", "system"):
        raise ContainmentError("QCP_ISABELLE_SYSTEMD_MODE must be user or system")
    tools = [shutil.which(name) for name in ("systemd-run", "systemctl")]
    if not all(tools):
        raise ContainmentError("Linux Isabelle checks require systemd-run and systemctl with an available "
                               "user service manager; no process-group-only fallback is used")
    return tools


def _systemctl(record, *args):
    _, ctl = _systemd_tools(record["systemd_mode"])
    argv = [ctl, "--no-ask-password", *(["--user"] if record["systemd_mode"] == "user" else []), *args]
    return subprocess.run(argv, capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=10)


def _linux_empty(record, *, stop=False):
    if not re.fullmatch(r"qcp-isabelle-[0-9a-f]{32}\.service", record["unit"]):
        raise ContainmentError("Invalid Isabelle service identity")
    if stop:
        stopped = _systemctl(record, "stop", "--no-block", record["unit"])
        # A collected unit may already be absent. The independent show below
        # still has to succeed; failure to connect is never considered empty.
        if stopped.returncode and "not loaded" not in stopped.stderr and "not found" not in stopped.stderr:
            raise ContainmentError("Cannot stop Isabelle service: " + stopped.stderr.strip())
    result = _systemctl(record, "show", record["unit"], "--property=LoadState", "--property=ActiveState",
                        "--property=ControlGroup")
    values = dict(line.split("=", 1) for line in result.stdout.splitlines() if "=" in line)
    if values.get("LoadState") == "not-found" and values.get("ActiveState") == "inactive":
        return True
    if result.returncode:
        raise ContainmentError("Cannot inspect Isabelle service: " + result.stderr.strip())
    if values.get("ActiveState") not in ("inactive", "failed"):
        return False
    group = values.get("ControlGroup", "")
    if not group:
        return True
    base = Path("/sys/fs/cgroup").resolve()
    path = (base / group.lstrip("/")).resolve()
    if not path.is_relative_to(base) or path == base:
        raise ContainmentError("Unexpected Isabelle cgroup path")
    events = path / "cgroup.events"
    if not events.exists():
        return True  # The inactive unit's cgroup has been removed by systemd.
    fields = dict(line.split() for line in events.read_text().splitlines())
    return fields.get("populated") == "0"


def _completion(directory, record):
    path = directory / "complete.json"
    if not path.exists():
        return None
    value = _read(path)
    if value.get("id") != record["id"]:
        raise ContainmentError("Isabelle completion identity mismatch")
    return value


def linux_command(record, helper, timeout):
    run, _ = _systemd_tools(record["systemd_mode"])
    identity = (["--property=User=" + str(os.getuid()), "--property=Group=" + str(os.getgid())]
                if record["systemd_mode"] == "system" else [])
    return [run, "--no-ask-password", *(["--user"] if record["systemd_mode"] == "user" else []),
            "--quiet", "--wait", "--pipe", "--collect", "--service-type=exec", "--unit=" + record["unit"],
            "--property=KillMode=control-group", "--property=SendSIGKILL=yes", "--property=TimeoutStopSec=5s",
            "--property=Restart=no", "--property=RemainAfterExit=no", *identity,
            "--property=RuntimeMaxSec=" + str(math.ceil(timeout + CLEANUP_SECONDS)), *helper]


def _receipt(directory, record, **values):
    _save(directory / "complete.json", {"id": record["id"], "finished_at": time.time(), **values})
    scope = record.get('resource_scope') or {}
    if values.get('cleanup_complete') and scope.get('ledger_directory'):
        index = safe_path(Path(scope['ledger_directory']) / (record['id'] + '.json'))
        if index.exists():
            value = _read(index)
            if value != {'directory': str(directory.resolve()), 'id': record['id']}:
                raise ContainmentError('Heap resource ledger identity mismatch')
            index.unlink()


def _windows_recovery(directory, record):
    """Recover only after both launchers exited in a verified Job namespace."""
    from isabelle_backend.process_windows import Job, process_exited, session_id
    if type(record.get('windows_session_id')) is not int:
        return None
    if record.get('job') != 'Local\\QCP_Isabelle_' + record['id']:
        raise ContainmentError('Invalid Isabelle Job identity')
    # Local\\ names refer to a Windows session, not the whole machine.
    # Old records without this identity cannot prove a missing Job was ours.
    if record.get('windows_session_id') != session_id():
        return None
    if (type(record.get('owner_pid')) is not int or record['owner_pid'] <= 0 or
            not isinstance(record.get('owner_token'), str) or not record['owner_token'].isdecimal()):
        raise ContainmentError('Invalid Isabelle owner identity')
    if not process_exited(record['owner_pid'], record['owner_token']):
        return None
    ready_path = directory / 'ready.json'
    if not ready_path.exists():
        return None  # A launcher may still be starting; absence alone proves nothing.
    ready = _read(ready_path)
    if ready.get('id') != record['id']:
        raise ContainmentError('Isabelle readiness identity mismatch')
    if not isinstance(ready.get('guardian_token'), str) or not ready['guardian_token'].isdecimal():
        return None
    if not process_exited(ready['guardian_pid'], ready['guardian_token']):
        return None
    identities = dict(owner_identity={'pid': record['owner_pid'], 'token': record['owner_token']},
                      guardian_identity={'pid': ready['guardian_pid'], 'token': ready['guardian_token']})
    try:
        job = Job(record['job'], existing=True)
    except FileNotFoundError:
        # Windows destroys a Job only after all its associated processes exit.
        # Both creators are dead, so the unique name cannot be created later.
        return {'reason': 'job-recovered-destroyed', 'windows_session_id': session_id(),
                'owner_exited': True, 'guardian_exited': True, 'job_destroyed': True, **identities}
    try:
        if job.active() != 0:
            return None
        return {'reason': 'job-recovered-empty', 'windows_session_id': session_id(),
                'owner_exited': True, 'guardian_exited': True, 'active_processes': 0, **identities}
    finally:
        job.close()


def ensure_previous_checks(*, timeout=CLEANUP_SECONDS, resource_scope=None):
    """Check conflicting resources under their permit and legacy admission lock."""
    base = process_directory()
    directories = set(base.iterdir())
    legacy = legacy_process_directory()
    if legacy is not None and legacy != base:
        directories.update(legacy.iterdir())
    if resource_scope and resource_scope.get('ledger_directory'):
        ledger = safe_path(resource_scope['ledger_directory'])
        for index in ledger.iterdir():
            safe_path(index)
            try:
                info = index.lstat()
            except FileNotFoundError:
                continue
            if not stat.S_ISREG(info.st_mode) or not re.fullmatch(r'[0-9a-f]{32}\.json', index.name):
                raise ContainmentError('Unexpected heap resource ledger entry')
            try:
                value = _read(index)
            except FileNotFoundError:
                continue
            directory = safe_path(value['directory'])
            if value['id'] != index.stem or directory.name != index.stem:
                raise ContainmentError('Heap resource ledger identity mismatch')
            if not (directory / 'record.json').is_file():
                raise ContainmentError('Heap resource process record is missing; cleanup unconfirmed')
            directories.add(directory)
    for directory in sorted(directories):
        if not directory.is_dir() or not _ID.fullmatch(directory.name):
            raise ContainmentError("Unexpected Isabelle process registry entry: " + str(directory))
        safe_path(directory)
        path = directory / "record.json"
        if not path.exists():
            # A directory created before its record cannot have launched a tool.
            continue
        record = _read(path)
        if record.get("id") != directory.name:
            raise ContainmentError("Isabelle process record identity mismatch")
        if not record.get("heap_guard"):
            continue
        from isabelle_backend.build_resources import conflicts
        if not conflicts(record.get('resource_scope'), resource_scope):
            continue
        deadline = time.monotonic() + timeout
        while True:
            completed = _completion(directory, record)
            if completed and completed.get("cleanup_complete"):
                break
            if record['platform'] == 'windows' and os.name == 'nt':
                evidence = _windows_recovery(directory, record)
                if evidence is not None:
                    _receipt(directory, record, cleanup_complete=True, returncode=125, **evidence)
                    break
            if record["platform"] == "linux":
                # A unit is created by a manager outside the calling process
                # group. An owner that has died cannot launch work: its pidfd
                # is checked by the service before the first child is created.
                if _linux_empty(record):
                    try:
                        owner = _owner(record["owner_pid"], record["owner_token"])
                    except (ProcessLookupError, FileNotFoundError):
                        owner = None
                    try:
                        if owner is None or owner.exited():
                            _receipt(directory, record, cleanup_complete=True, reason="service-recovered-inactive")
                            break
                    finally:
                        if owner:
                            owner.close()
            if time.monotonic() >= deadline:
                raise ContainmentError("Previous Isabelle check lacks confirmed process cleanup; no new build was started: "
                                       + str(directory))
            time.sleep(0.1)


def _service(directory):
    """The main process of the Windows guardian or Linux transient service."""
    directory = safe_path(directory)
    record = _read(directory / "record.json")
    config_path = directory / "launch.json"
    config = _read(config_path)
    config_path.unlink()  # Environment values are not retained in receipts.
    owner = job = child = None
    launched = False
    reason, code = "startup-error", 127
    started = time.monotonic()
    try:
        owner = _owner(record["owner_pid"], record["owner_token"])
        if owner.exited():
            reason, code = "owner-exit-before-launch", 130
            return
        with (directory / "stdout.log").open("ab", buffering=0) as stdout, (directory / "stderr.log").open("ab", buffering=0) as stderr:
            if os.name == "nt":
                from isabelle_backend.process_windows import Job
                job = Job(record["job"])
                child = job.launch(config["argv"], config["cwd"], stdout, stderr)
            else:
                child = subprocess.Popen(config["argv"], cwd=config["cwd"], env=config["environment"],
                                         stdin=subprocess.DEVNULL, stdout=stdout, stderr=stderr, start_new_session=True)
            launched = True
            ready = {"id": record["id"], "guardian_pid": os.getpid(),
                     "root_pid": child.pid, "started_at": time.time()}
            if os.name == 'nt':
                ready['guardian_token'] = _own_token()
            _save(directory / "ready.json", ready)
            reason = "exit"
            while child.poll() is None:
                if owner.exited():
                    reason, code = "owner-exit", 130
                    break
                if (directory / "cancel").exists():
                    reason, code = "cancel", 130
                    break
                if time.monotonic() - started >= config["timeout"]:
                    reason, code = "timeout", 124
                    break
                time.sleep(0.05)
            else:
                code = child.poll()
    except BaseException as error:
        with (directory / "stderr.log").open("a", encoding="utf-8") as log:
            log.write("\nIsabelle process containment error: " + str(error) + "\n")
    finally:
        if os.name == "nt":
            cleaned = not launched
            try:
                if job:
                    job.terminate(CLEANUP_SECONDS)
                    cleaned = job.active() == 0
                _receipt(directory, record, cleanup_complete=cleaned, reason=reason, returncode=code)
            finally:
                if child:
                    child.close()
                if job:
                    job.close()
        else:
            # This is deliberately not a cleanup certificate. systemd still
            # has to stop all descendants after this service main process exits.
            _save(directory / "service-result.json", {"id": record["id"], "reason": reason, "returncode": code})
        if owner:
            owner.close()
    return code


def _text(path):
    try:
        return path.read_text(encoding="utf-8", errors="replace")
    except FileNotFoundError:
        return ""


def run_contained_process(argv, *, cwd, timeout_seconds, environment=None, progress_callback=None,
                          heap_guard=False, poll_interval_seconds=0.1,
                          resource_scope=None, on_registered=None):
    """Run one Isabelle command; fail closed if exit cannot be confirmed."""
    if not math.isfinite(timeout_seconds) or timeout_seconds <= 0:
        raise ValueError("Isabelle execution timeout must be positive and finite")
    if not math.isfinite(poll_interval_seconds) or poll_interval_seconds <= 0:
        raise ValueError("Isabelle polling interval must be positive and finite")
    control = os.environ.get(CONTROL_SIGNAL_ENV)
    stopped = lambda: bool(control and control_signal_requests_stop(Path(control)))
    if stopped():
        raise ProcessCancelled("Isabelle command cancelled before launch")
    key = uuid.uuid4().hex
    directory = process_directory() / key
    directory.mkdir(mode=0o700)
    record = {"id": key, "platform": "windows" if os.name == "nt" else sys.platform,
              "owner_pid": os.getpid(), "owner_token": _own_token(), "heap_guard": bool(heap_guard),
              "registered_at": time.time()}
    if resource_scope is not None:
        record['resource_scope'] = resource_scope
    if os.name == "nt":
        from isabelle_backend.process_windows import session_id
        record["job"] = "Local\\QCP_Isabelle_" + key
        record['windows_session_id'] = session_id()
    elif sys.platform == "linux":
        if not Path("/sys/fs/cgroup/cgroup.controllers").is_file():
            raise ContainmentError("Linux Isabelle checks require cgroup v2")
        record.update(unit="qcp-isabelle-" + key + ".service",
                      systemd_mode=os.environ.get("QCP_ISABELLE_SYSTEMD_MODE", "user"))
        _systemd_tools(record["systemd_mode"])
    else:
        raise ContainmentError("Unsupported Isabelle process platform")
    _save(directory / "record.json", record)
    config = {"argv": list(map(str, argv)), "cwd": str(Path(cwd).resolve()), "timeout": timeout_seconds}
    if os.name != "nt":
        config["environment"] = dict(os.environ if environment is None else environment)
    fd = os.open(directory / "launch.json", os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
    with os.fdopen(fd, "w", encoding="utf-8") as stream:
        json.dump(config, stream)
    helper = [sys.executable, "-B", str(Path(__file__).resolve()), "--service", str(directory)]
    if os.name != "nt":
        helper = linux_command(record, helper, timeout_seconds)
    started = time.monotonic()
    proc = None
    cancelled = timed_out = False
    cleaned = False
    failure = ""
    next_progress = 5.0
    try:
        if resource_scope and resource_scope.get('ledger_directory'):
            ledger = safe_path(resource_scope['ledger_directory'])
            _save(ledger / (key + '.json'), {'directory': str(directory.resolve()), 'id': key})
        if on_registered is not None:
            on_registered()
        with (directory / "launcher.log").open("wb") as log:
            proc = subprocess.Popen(helper, cwd=cwd, env=environment, stdin=subprocess.DEVNULL, stdout=log, stderr=log,
                                    **({"creationflags": subprocess.CREATE_NEW_PROCESS_GROUP | subprocess.CREATE_NO_WINDOW}
                                       if os.name == "nt" else {"start_new_session": True}))
            cleanup_deadline = None
            while proc.poll() is None:
                elapsed = time.monotonic() - started
                cancelled = cancelled or stopped()
                timed_out = timed_out or elapsed >= timeout_seconds
                if cancelled or timed_out:
                    (directory / "cancel").touch()
                    if cleanup_deadline is None:
                        cleanup_deadline = time.monotonic() + CLEANUP_SECONDS
                    if time.monotonic() >= cleanup_deadline:
                        break
                if progress_callback and elapsed >= next_progress:
                    progress_callback(elapsed, _text(directory / "stdout.log"), _text(directory / "stderr.log"))
                    next_progress = elapsed + 5.0
                time.sleep(poll_interval_seconds)
        if os.name == "nt":
            completed = _completion(directory, record)
            if not completed or not completed.get("cleanup_complete"):
                from isabelle_backend.process_windows import Job
                try:
                    job = Job(record["job"], existing=True)
                except FileNotFoundError:
                    job = None
                if job:
                    try:
                        job.terminate(CLEANUP_SECONDS)
                        _receipt(directory, record, cleanup_complete=True, reason="client-cleanup", returncode=125)
                    finally:
                        job.close()
            completed = _completion(directory, record)
            cleaned = bool(completed and completed.get("cleanup_complete"))
            code = completed.get("returncode", 125) if completed else 125
        else:
            if proc.poll() is None:
                _linux_empty(record, stop=True)
            deadline = time.monotonic() + CLEANUP_SECONDS
            while not _linux_empty(record):
                if time.monotonic() >= deadline:
                    raise ContainmentError("Isabelle service cgroup is still active")
                time.sleep(0.1)
            # --wait plus an inactive service confirms all group members stopped.
            cleaned = True
            service = _read(directory / "service-result.json") if (directory / "service-result.json").exists() else {}
            # A relay failure or killed service main without its result is a
            # tooling failure, not a failed mathematical verification.
            code = service.get("returncode", 125)
            if service and service.get("id") != key:
                raise ContainmentError("Isabelle service result identity mismatch")
            _receipt(directory, record, cleanup_complete=True, reason=service.get("reason", "service-exit"), returncode=code)
        if cancelled:
            error = ProcessCancelled("Isabelle command cancelled; cleanup " + ("confirmed" if cleaned else "not confirmed"))
            error.cleanup_incomplete = not cleaned
            raise error
        if timed_out:
            code = 124
        if not cleaned:
            code = 125
            failure = "\nIsabelle process cleanup is unconfirmed; subsequent heap checks are blocked."
        return Result(code, _text(directory / "stdout.log"),
                      _text(directory / "stderr.log") + _text(directory / "launcher.log") + failure,
                      cleanup_incomplete=not cleaned,
                      containment={"directory": str(directory), "platform": record["platform"],
                                   "cleanup_complete": cleaned, "id": key})
    except ProcessCancelled:
        raise
    except BaseException:
        (directory / "cancel").touch()
        # A killed guardian closes the Windows Job. The Linux service manager
        # remains outside this process tree and kills the entire service cgroup.
        if os.name != "nt":
            try:
                _linux_empty(record, stop=True)
            except (OSError, subprocess.SubprocessError, ContainmentError):
                pass  # Keep the pending record; never certify unknown cleanup.
        raise
    finally:
        if proc and proc.poll() is None:
            (directory / "cancel").touch()
            try:
                # Preserve the original exception, but first give the guardian
                # a bounded opportunity to write a real cleanup certificate.
                proc.wait(timeout=CLEANUP_SECONDS)
            except (OSError, subprocess.TimeoutExpired):
                proc.kill()
                try:
                    proc.wait(timeout=5)
                except (OSError, subprocess.TimeoutExpired):
                    pass
        # The private service consumes this file before starting any command.
        # If startup failed, do not retain environment values on disk.
        (directory / "launch.json").unlink(missing_ok=True)


if __name__ == "__main__":
    if len(sys.argv) != 3 or sys.argv[1] != "--service":
        raise SystemExit("Internal Isabelle process service: expected --service DIRECTORY")
    raise SystemExit(_service(Path(sys.argv[2])))
