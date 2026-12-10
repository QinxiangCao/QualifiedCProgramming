"""Isabelle source boundaries and manifest identities used by the controller.

Text checks protect edit ownership. They do not establish provability; the
generated-package checker independently checks kernel propositions and proofs.
"""
from __future__ import annotations

import hashlib
import importlib.util
import json
import math
import os
import re
import shutil
import sys
import tempfile
import time
from contextlib import contextmanager
from functools import lru_cache
from pathlib import Path


@lru_cache(maxsize=1)
def source_parser():
    root = Path(__file__).resolve().parents[4]
    path = root / "Isabelle/CPredInterface/tools/proof_manifest.py"
    spec = importlib.util.spec_from_file_location("qcp_isabelle_proof_manifest", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def manifest_rows(directory: Path) -> list[list[str]]:
    annotation_tools()
    from package_replay import materialize
    directory = materialize(directory)
    return [line.split("\t") for line in (directory / "ISABELLE_GOALS.tsv").read_text(encoding="utf-8").splitlines() if line]


def register_replay(state):
    annotation_tools()
    from package_replay import register
    def generate(output):
        from isabelle_backend.generation import generate_candidate
        def inputs():
            return {str(path): fingerprint(path) for path in annotation_paths(state)}
        before = inputs()
        result = generate_candidate(state, output)
        if result.get('status') != 'passed':
            raise ValueError('source metadata replay failed: ' + str(result))
        if before != inputs():
            raise ValueError('source inputs changed during metadata replay')
    register(Path(state['main_root']) / state['target_files']['formal_directory'], generate)


def manual_index(path: Path, *, rows=None, role="primary-manual") -> dict:
    """Use generator roles, never theorem spelling, to classify obligations."""
    rows = manifest_rows(path.parent) if rows is None else rows
    if role == "primary-manual" and any(r[0] == "goal" and r[2] == "strategy" for r in rows):
        role = "strategy"
    text = path.read_text(encoding="utf-8")
    declarations = source_parser().text_declarations(text)
    by_theorem = {item["name"]: item for item in declarations}
    if len(by_theorem) != len(declarations):
        raise ValueError("duplicate manual theorem identity")
    primaries = [r[1] for r in rows if r[0] == "goal" and r[2] == role]
    splits = [r[1] for r in rows if r[0] == "goal" and r[2] == "split"] if role == "primary-manual" else []
    parents = {}
    for name in splits:
        matches = [parent for parent in primaries if re.fullmatch(re.escape(parent) + r"_split_goal_(?:[0-9]+|spatial)", name)]
        if len(matches) != 1:
            raise ValueError("split goal has no unambiguous generated primary parent: " + name)
        parents[name] = matches[0]
    required = {"proof_of_" + name for name in primaries}
    expected = {"proof_of_" + name for name in primaries + splits}
    if not required <= set(by_theorem) <= expected:
        raise ValueError("manual declarations differ from generated primary-manual obligations")
    index = {}
    for name in primaries + splits:
        declaration = by_theorem.get("proof_of_" + name)
        if declaration is None:
            # Optional split drafts may be absent after a direct proof. Their
            # propositions still belong to the sealed goal theory/manifest.
            parameters = [r[3] for r in rows if r[0] == "type_parameter" and r[1] == name]
            statement = 'lemma proof_of_' + name + ': "vc.' + name + ''.join(' TYPE(' + p + ')' for p in parameters) + '" '
            index[name] = {"name": name, "parent": parents[name], "theorem": "proof_of_" + name,
                          "statement": statement, "declaration_present": False,
                          "statement_sha256": hashlib.sha256(statement.encode()).hexdigest()}
            continue
        index[name] = {"name": name, "parent": parents.get(name), "theorem": declaration["name"],
                       "statement": text[declaration["start"]:declaration["body_start"]],
                       "statement_sha256": declaration["statement_sha256"]}
    return {"by_name": index, "top_level": primaries, "split_goals": {name: [split for split in splits if parents[split] == name] for name in primaries}, "backend": "isabelle"}


def edit_errors(seed: Path, candidate: Path, assigned: set[str], *, complete=True) -> list[str]:
    parser = source_parser()
    try:
        declarations = parser.check_edit(seed, candidate)
        left, right = seed.read_text(encoding="utf-8"), candidate.read_text(encoding="utf-8")
        candidate_declarations = {item["name"]: item for item in parser.text_declarations(right)}
        errors = []
        names = {"proof_of_" + name for name in assigned}
        if names - {item["name"] for item in declarations}:
            errors.append("assignment contains an absent primary theorem")
        for original in declarations:
            changed = candidate_declarations[original["name"]]
            body = right[changed["body_start"]:changed["end"]]
            if original["name"] not in names:
                before = left[original["body_start"]:original["end"]]
                if body != before:
                    errors.append("unassigned proof changed: " + original["name"])
            elif complete:
                errors.extend(proof_safety_errors(body))
        return errors
    except (OSError, ValueError) as exc:
        return [str(exc)]


def proof_safety_errors(text: str) -> list[str]:
    forbidden = {"sorry", "oops", "axiomatization", "axioms", "oracle", "ML", "ML_file", "setup", "local_setup", "declaration", "attribute_setup", "method_setup", "Pure.skip_proof", "Skip_Proof.make_thm"}
    return ["unapproved proof command: " + token for token, _, _ in source_parser().tokens(text) if token in forbidden]


def library_surface(text: str) -> dict:
    """Freeze the existing library token prefix, allowing only later additions.

    Prefix comparison also retains locale boundaries and interpretations, which
    cannot safely be ignored while comparing individual declaration names.
    """
    tokens = [token for token, _, _ in source_parser().tokens(text)]
    if not tokens or tokens[0] != "theory" or tokens[-1] != "end":
        raise ValueError("case library must be a complete Isabelle theory")
    return {"declarations": {"theory_prefix": json.dumps(tokens[:-1], ensure_ascii=True)}, "imports": {}}


def library_prefix_preserved(before: str, after: str) -> bool:
    """Allow imports to be added to an empty theory seed, not to frozen code.

    Keep the stored token representation unchanged so existing runs retain
    their original freeze evidence. Nonempty theories use exact prefix checks:
    new parents could otherwise change existing unqualified name bindings.
    """
    try:
        original, current = json.loads(before), json.loads(after)
    except (TypeError, ValueError):
        return False
    if not all(isinstance(items, list) and all(isinstance(t, str) for t in items)
               for items in (original, current)):
        return False
    if any(len(items) < 3 or items[0] != "theory" for items in (original, current)):
        return False
    if current[:len(original)] == original:
        return True
    # Only the simple, body-free header generated by init-run is extensible.
    # Header keywords/abbreviations and all locale/context boundaries stay frozen.
    if (len(original) < 5 or original[0] != "theory"
            or original[2] != "imports" or original[-1] != "begin"
            or current[:3] != original[:3]):
        return False
    try:
        boundary = current.index("begin", 3)
    except ValueError:
        return False
    old_imports, new_imports = original[3:-1], current[3:boundary]
    def import_name(token):
        return (token not in {"keywords", "abbrevs", "begin", "end"}
                and bool(re.fullmatch(r'[A-Za-z_][\w\'.]*|"(?:[^"\\]|\\.)*"', token)))
    if not old_imports or not all(import_name(t) for t in old_imports + new_imports):
        return False
    if any(new_imports.count(t) != old_imports.count(t) for t in set(old_imports)):
        return False
    # Preserve each old spelling, multiplicity and relative import order.
    remaining = iter(new_imports)
    return all(any(value == expected for value in remaining) for expected in old_imports)


def library_prefix_errors(baseline: dict, text: str) -> list[str]:
    current = library_surface(text)["declarations"]["theory_prefix"]
    if not library_prefix_preserved(baseline["declarations"]["theory_prefix"], current):
        return ["frozen Isabelle library declaration or context changed"]
    return []


def fingerprint(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def isabelle_path(path: Path) -> str:
    value = path.resolve().as_posix()
    return "/cygdrive/" + value[0].lower() + "/" + value[3:] if re.match(r"^[A-Za-z]:/", value) else value


_LOCK_PROGRESS_INTERVAL = 30.0


def _build_lock_info(root):
    info = {"pid": os.getpid(), "workspace": str(root), "acquired_at": time.time()}
    for flag in ("run", "group", "target-kind"):
        option = "--" + flag
        if option in sys.argv and sys.argv.index(option) + 1 < len(sys.argv):
            info[flag] = sys.argv[sys.argv.index(option) + 1]
    return info


def _read_build_lock_info(path):
    try:
        if path.is_symlink() or not path.is_file() or path.stat().st_size > 16384:
            return {}
        value = json.loads(path.read_text(encoding="utf-8"))
        return value if isinstance(value, dict) else {}
    except (OSError, ValueError):
        return {}


def _publish_build_lock_info(path, info):
    temporary = None
    try:
        with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", dir=path.parent,
                                         prefix=".holder-", delete=False) as stream:
            temporary = Path(stream.name)
            json.dump(info, stream)
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(temporary, path)
    except OSError as error:
        print("[QCP] Isabelle lock diagnostics unavailable: " + str(error), file=sys.stderr, flush=True)
    finally:
        if temporary is not None:
            try:
                temporary.unlink(missing_ok=True)
            except OSError:
                pass


@contextmanager
def parent_build_lock(root: Path, *, timeout: float = 1800):
    """Admit registered checks in FIFO order while retaining the OS heap lock."""
    from isabelle_backend.locks import fifo_lock
    lock = Path(tempfile.gettempdir()) / "qcp-isabelle-parent-build/controller.lock"
    next_report = _LOCK_PROGRESS_INTERVAL
    owner_file = lock.parent / "holder.json"
    def progress(elapsed):
        nonlocal next_report
        if elapsed >= next_report:
            owner = _read_build_lock_info(owner_file)
            print(f"[QCP] Isabelle shared lock wait: {elapsed:.0f}s; owner="
                  + json.dumps(owner or {"status": "unavailable"}, ensure_ascii=True),
                  file=sys.stderr, flush=True)
            next_report = elapsed + _LOCK_PROGRESS_INTERVAL
    with fifo_lock(lock, timeout=timeout, on_wait=progress) as timing:
        try:
            _publish_build_lock_info(owner_file, {**_build_lock_info(root), "queue_ticket": timing["ticket"]})
            yield timing
        finally:
            if _read_build_lock_info(owner_file).get("pid") == os.getpid():
                try:
                    owner_file.unlink(missing_ok=True)
                except OSError:
                    pass


@contextmanager
def strategy_registry_lock(root: Path):
    """Registry creation/reuse does not read or write Isabelle heaps."""
    from isabelle_backend.locks import file_mutex
    with file_mutex(root / ".tmp/isabelle-strategy-tasks.lock"):
        yield


def check_budgets():
    values = []
    for name in ("QCP_ISABELLE_QUEUE_TIMEOUT_SECONDS", "QCP_ISABELLE_EXEC_TIMEOUT_SECONDS"):
        try:
            value = float(os.environ.get(name, "1800"))
        except ValueError:
            raise ValueError(name + " must be a finite positive number") from None
        if not math.isfinite(value) or value <= 0:
            raise ValueError(name + " must be a finite positive number")
        values.append(value)
    return tuple(values)


def run_check(state, argv, *, label, report=None, budgets=None):
    from atomic_file import atomic_write_text
    from process_adapter import ProcessCancelled
    from isabelle_backend.process import ensure_previous_checks, ContainmentError
    queue_budget, execution_budget = budgets or check_budgets()
    started = time.monotonic()
    timing = {"queue_timeout_seconds": queue_budget, "execution_timeout_seconds": execution_budget,
              "queue_seconds": 0.0, "execution_seconds": 0.0, "phase": "queue"}
    report_before = (report.stat().st_mtime_ns, report.stat().st_size) if report is not None and report.is_file() else None
    executing = None
    try:
        try:
            # Heap admission belongs to private_build: only its Scala child
            # reads/writes heaps. The outer checker protects source/audit work
            # and must not hold a whole-command heap mutex.
            executing = time.monotonic()
            timing["phase"] = "execution"
            result = run_tool(state, argv, label=label,
                              timeout_seconds=queue_budget + execution_budget + 120, heap_guard=False)
            timing["phase"] = "complete"
        except TimeoutError as error:
            result = {"status": "failed", "returncode": 124, "errors": [str(error)],
                      "first_failure": {"category": "tooling", "kind":
                          "queue-timeout" if executing is None else "execution-timeout", "message": str(error)}}
        except (OSError, ContainmentError) as error:
            result = {"status": "failed", "returncode": 125, "errors": [str(error)],
                      "first_failure": {"category": "tooling", "kind": "process-containment", "message": str(error)}}
        timing["outcome"] = ("cleanup-unconfirmed" if result.get("first_failure", {}).get("kind") == "process-containment" else
                             "queue-timeout" if executing is None else
                             "cancelled" if result.get("cancelled") or result.get("returncode") == 130 else
                             "execution-timeout" if result.get("returncode") == 124 else
                             "passed" if result["status"] == "passed" else "check-failed")
        result["runtime"] = timing
        return result
    except ProcessCancelled:
        timing["outcome"] = "cancelled"
        raise
    finally:
        finished = time.monotonic()
        timing["total_seconds"] = finished - started
        if executing is None:
            timing["queue_seconds"] = finished - started
        else:
            timing["execution_seconds"] = finished - executing
        timing['timing_scope'] = 'outer-command'
        timing['command_seconds'] = finished - started
        if (report is not None and report.is_file()
                and (report.stat().st_mtime_ns, report.stat().st_size) != report_before):
            try:
                evidence = json.loads(report.read_text(encoding='utf-8'))
                inner = evidence.get('build_runtime')
                if inner:
                    timing.update({name: inner[name] for name in
                        ('queue_seconds', 'execution_seconds', 'preparation_seconds', 'startup_seconds')
                        if name in inner})
                    timing['timing_scope'] = 'private-build'
                    timing['outcome'] = inner.get('outcome', timing.get('outcome'))
                parent = evidence.get('strategy_parent_cache')
                if parent:
                    timing['strategy_preparation_seconds'] = parent['total_seconds']
            except (OSError, ValueError, KeyError, TypeError):
                pass  # Missing diagnostics never change the actual tool result.
        if report is not None:
            runtime_report = report.with_name(report.stem + "-runtime.json")
            try:
                atomic_write_text(runtime_report, json.dumps(timing, indent=2) + "\n")
            except OSError as error:
                timing["record_error"] = str(error)
                print("[QCP] Isabelle runtime diagnostic unavailable: " + str(error), file=sys.stderr, flush=True)


def run_tool(state: dict, argv: list[str], *, label: str, timeout_seconds: float = 1800, heap_guard=False) -> dict:
    from process_adapter import tool_progress
    from isabelle_backend.process import run_contained_process, ContainmentError
    if timeout_seconds <= 0:
        return {"status": "failed", "returncode": 124, "errors": ["command budget exhausted before launch"]}
    try:
        result = run_contained_process(argv, cwd=Path(state["main_root"]), timeout_seconds=timeout_seconds,
                                       progress_callback=tool_progress(label), heap_guard=heap_guard)
    except (OSError, ContainmentError) as error:
        return {"status": "failed", "returncode": 125, "errors": [str(error)],
                "first_failure": {"category": "tooling", "kind": "process-containment", "message": str(error)}}
    return {"status": "passed" if result.returncode == 0 else "failed", "returncode": result.returncode,
            "cleanup_incomplete": result.cleanup_incomplete, "cancelled": result.cancelled,
            "containment": result.containment,
            "command": argv, "stdout_tail": result.stdout[-12000:], "stderr_tail": result.stderr[-12000:],
            **({"first_failure": {"category": "tooling" if result.returncode in (124, 125, 127, 130) else "verification",
                "kind": "isabelle-check", "message": (result.stderr or result.stdout)[-3000:]}} if result.returncode else {})}


def check_package(state: dict, directory: Path, *, mode: str, report: Path, extra_directories=(), assigned=(), required_splits=()) -> dict:
    budgets = check_budgets()
    root = Path(state["main_root"])
    tool = Path(__file__).resolve().parents[4] / "Isabelle/CPredInterface/tools/check_generated.py"
    argv = [sys.executable, "-B", str(tool), str(directory), "--mode", mode, "--timeout", str(math.ceil(budgets[1])), "--report", str(report)]
    if mode == "templates":
        argv += ["--diagnostics-dir", str(report.parent / (report.stem + "-diagnostics"))]
    for extra in extra_directories:
        argv += ["--directory", str(extra)]
    from isabelle_backend.strategies import accepted_dependency_directories, template_dependency_directories
    dependencies = template_dependency_directories(state) if mode in ("goals", "templates") else accepted_dependency_directories(state)
    for extra in dependencies:
        argv += ["--directory", str(extra)]
    math_directories, math_records, math_inputs = [], [], {}
    try:
        if state.get("backend") == "isabelle":
            from controller_state import _load_state
            managed_sessions = {_load_state(root / "verification_runs" / record["run_id"])
                                ["backend_options"]["session"]
                                for record in state.get("strategy_dependencies", [])}
            configured_sessions, config_inputs = library_session_dependencies(state)
            additional = [name for name in configured_sessions if name not in managed_sessions]
            math_directories, math_records, registry_inputs = library_dependency_directories(state, additional)
            math_inputs.update(config_inputs)
            math_inputs.update(registry_inputs)
            math_inputs.update(ancestor_build_inputs(math_directories))
            for extra in math_directories:
                if extra not in dependencies:
                    argv += ["--directory", str(extra)]
    except (OSError, ValueError) as error:
        return {"status": "failed", "errors": [str(error)]}
    for name in assigned:
        argv += ["--assigned-manual", name]
    for name in required_splits:
        argv += ["--required-split", name]
    if (state['target_files'].get('c_file') or state['target_files'].get('source_file')) and (not (directory / 'ISABELLE_GOALS.tsv').is_file() or any(
            not (Path(path) / 'ISABELLE_GOALS.tsv').is_file()
            for path in (*dependencies, *extra_directories) if list(Path(path).glob('*_strategy_goal.thy')))):
        target = state['target_files']
        argv += ['--input-source', str(root / target.get('c_file', target.get('source_file')))]
        if state.get('task_kind') == 'strategy':
            includes = state['backend_options'].get('include', [])
            slp = []
            extra = []
        else:
            from symexec_tooling import _symexec_search_paths, _extra_symexec_flags
            includes, slp = _symexec_search_paths(root, Path(target['c_file']))
            extra = _extra_symexec_flags(Path(target['c_file']).relative_to('QCP_examples'))
        for include in includes:
            argv += ['--include', str(root / include)]
        for physical, logical in slp:
            for argument in ('-slp', physical, logical):
                argv += ['--extra-arg=' + argument]
        for argument in extra:
            argv += ['--extra-arg=' + argument]
    argv += ["--isabelle-command", *state["backend_options"]["command"]]
    before = {str(path): fingerprint(path) for path in directory.iterdir() if path.is_file()}
    result = run_check(state, argv, label="Isabelle " + mode, report=report, budgets=budgets)
    if any(not Path(path).is_file() or fingerprint(Path(path)) != sha for path, sha in before.items()):
        return {"status": "failed", "errors": ["Isabelle package inputs changed during validation"]}
    if any(not Path(path).is_file() or fingerprint(Path(path)) != sha for path, sha in math_inputs.items()):
        return {"status": "failed", "errors": ["Isabelle mathematical ancestor inputs changed during validation"]}
    if math_records:
        try:
            after_directories, after_records, _ = library_dependency_directories(state, additional)
            if after_directories != math_directories or after_records != math_records:
                raise ValueError("Isabelle mathematical ancestors changed during validation")
        except (OSError, ValueError) as error:
            return {"status": "failed", "errors": [str(error)]}
    result["mathematical_ancestors"] = math_records
    result["mathematical_ancestor_input_sha256"] = math_inputs
    if result["status"] == "passed":
        result["evidence"] = json.loads(report.read_text(encoding="utf-8"))
    return result


def strategy_session_theories(rows: list[list[str]]) -> dict[str, set[str]]:
    """Identify generated strategy sessions from their registered theory owners."""
    theories = {row[2].rsplit('.', 1)[0] for row in rows
                if len(row) == 3 and row[0] == 'strategy' and '.' in row[2]}
    theories.update(row[2] for row in rows if len(row) == 3 and row[0] == 'strategy_proof')
    leaves = {name.rsplit('.', 1)[-1] for name in theories}
    theories.update(row[1] for row in rows if len(row) == 2 and row[0] == 'import'
                    and row[1].rsplit('.', 1)[-1] in leaves)
    result: dict[str, set[str]] = {}
    for theory in theories:
        if '.' in theory:
            result.setdefault(theory.split('.', 1)[0], set()).update(
                (theory, theory.rsplit('.', 1)[-1]))
    return result


def annotation_tools():
    path = Path(__file__).resolve().parents[4] / "Isabelle/CPredInterface/tools"
    if str(path) not in sys.path:
        sys.path.insert(0, str(path))
    import package_paths
    return package_paths


def annotation_paths(state):
    from symexec_tooling import _symexec_search_paths
    root = Path(state["main_root"])
    target = state["target_files"]
    source = root / target.get("c_file", target.get("source_file"))
    if state.get("task_kind") == "strategy":
        includes = [root / value for value in state["backend_options"].get("include", [])]
    else:
        includes, _ = _symexec_search_paths(root, Path(target["c_file"]))
        includes = [root / value for value in includes]
    from path_utils import fixed_path_under
    paths=annotation_tools().source_dependencies(source, includes)
    manifest=root/target['formal_directory']/'ISABELLE_GOALS.tsv'
    if manifest.is_file():
        rows=manifest_rows(manifest.parent)
        if ['interface_version','6'] in rows:
            for row in rows:
                if row[0]=='input_dependency':
                    path=fixed_path_under(Path(row[1]),root,label="parsed annotation source")
                    if path.is_file() and path not in paths:paths.append(path)
    return [fixed_path_under(path,root,label="annotation source") for path in paths]


def library_session_dependencies(state: dict, *, library_text: str | None = None):
    source = Path(state["main_root"]) / state["target_files"]["formal_case_lib"]
    if not source.is_file(): return [], {}
    text = source.read_text(encoding="utf-8") if library_text is None else library_text
    names = annotation_tools().theory_imports(text)
    sessions = list(dict.fromkeys(name.rsplit('.', 1)[0] for name in names if '.' in name
                                and not name.startswith('SimpleC_Printer_Interface.')))
    if any(not re.fullmatch(r"[A-Za-z][A-Za-z0-9_'.-]*", name) for name in sessions):
        raise ValueError("invalid imported session name")
    if state["backend_options"]["session"] in sessions:
        raise ValueError("case library cannot depend on its generated session")
    return sessions, {}


def library_dependency_directories(state: dict, sessions: list[str]):
    """Resolve controlled strategy ancestors from their generated task cache."""
    root = Path(state["main_root"])
    cache_path = root / ".tmp/isabelle-strategy-tasks.json"
    cache = json.loads(cache_path.read_text(encoding="utf-8")) if cache_path.is_file() else {}
    if not isinstance(cache, dict): raise ValueError("invalid controlled strategy task cache")
    if not cache:
        if any(name.startswith('Strategy_') for name in sessions):
            raise ValueError("no current completed strategy task for library")
        return [], [], {}
    from controller_state import _load_state
    from isabelle_backend.strategies import strategy_input_errors, accepted_dependency_directories
    directories, records, unavailable = [], [], {}
    from path_utils import fixed_path_under
    for version, run_id in cache.items():
        task = fixed_path_under(root / "verification_runs" / run_id, root / "verification_runs", label="controlled library task")
        # Old tasks remain owned by their original controller.
        try:
            child = _load_state(task)
        except SystemExit:
            continue
        session = child["backend_options"].get("session")
        if session not in sessions: continue
        if child.get("task_kind") != "strategy" or child.get("backend") != "isabelle" or Path(child["main_root"]).resolve() != root.resolve():
            raise ValueError("library ancestor is not a controlled Isabelle strategy task")
        if child["backend_options"].get("strategy_version") != version:
            raise ValueError("strategy task cache version mismatch")
        errors = strategy_input_errors(child)
        if errors:
            # The version cache retains historical tasks. Only a task whose
            # current inputs and publication identity still match can own the
            # imported ancestor; an obsolete version is not a second candidate.
            unavailable.setdefault(session, []).extend(errors)
            continue
        if any(child["backend_options"].get(k) != state["backend_options"].get(k) for k in ('arch','endian')):
            raise ValueError("library strategy profile differs from case")
        if child["phase"] != "done":
            raise ValueError("library strategy ancestor is not complete for current inputs: " + session)
        if any(r["session"] == session for r in records):
            raise ValueError("ambiguous library strategy ancestor: " + session)
        record = dict(identity=child["target_files"]["source_file"],run_id=run_id,
                      version=child["backend_options"]["strategy_version"],session=session)
        records.append(record)
        accepted=accepted_dependency_directories({**state,"strategy_dependencies":[record]})
        if any(not (Path(p)/'ROOT').is_file() for p in accepted):
            raise ValueError("library dependency session ROOT is missing")
        directories.extend(accepted)
    missing = [s for s in sessions if s.startswith('Strategy_') and not any(r['session']==s for r in records)]
    if missing:
        detail = '; '.join(session + ': ' + ', '.join(dict.fromkeys(unavailable.get(session, [])))
                           for session in missing if unavailable.get(session))
        raise ValueError("no current completed strategy task for library: " + ', '.join(missing)
                         + (" (" + detail + ")" if detail else ""))
    return list(dict.fromkeys(directories)), records, {}


def ancestor_build_inputs(directories):
    from path_utils import fixed_path_under
    inputs = {}
    for ancestor in directories:
        paths = {ancestor / "ROOT"}
        paths.update(ancestor.rglob("*.thy"))
        paths.update(ancestor.rglob("*.ML"))
        if (ancestor / "ROOTS").is_file():
            paths.add(ancestor / "ROOTS")
        for path in paths:
            path = fixed_path_under(path, ancestor, label="mathematical ancestor build input")
            inputs[str(path)] = fingerprint(path)
    return inputs


def check_library(state: dict, source: Path, directory: Path) -> dict:
    """Check the library even if no generated VC imports it."""
    budgets = check_budgets()
    text = source.read_text(encoding="utf-8")
    errors = proof_safety_errors(text)
    forbidden = {Path(state["target_files"][key]).stem for key in ("goal_file", "proof_auto_file", "proof_manual_file", "goal_check_file")}
    for token, _, _ in source_parser().tokens(text):
        if token.strip('"').split('.')[-1] in forbidden:
            errors.append("case library depends on current generated proofs: " + token)
    if errors:
        return {"status": "failed", "errors": errors}
    local_inputs = {path: fingerprint(path) for path in source.parent.glob("*.thy")
                    if path.stem not in forbidden}
    try:
        library_text = '\n'.join(path.read_text(encoding='utf-8') for path in local_inputs)
        dependencies, dependency_inputs = library_session_dependencies(state, library_text=library_text)
        dependency_directories, dependency_records, registry_inputs = library_dependency_directories(state, dependencies)
        dependency_inputs.update(registry_inputs)
        dependency_inputs.update(ancestor_build_inputs(dependency_directories))
        dependency_inputs.update({str(path): sha for path, sha in local_inputs.items()})
    except (OSError, ValueError) as error:
        return {"status": "failed", "errors": [str(error)]}
    root = Path(state["main_root"])
    original = fingerprint(source)
    directory.mkdir(parents=True, exist_ok=True)
    annotation_tools()
    from private_build import audit_directory
    # Keep SQLite heap/log paths independent of deep controller report paths.
    with audit_directory(prefix="qcp-lib-") as temporary:
        audit = Path(temporary)
        shutil.copy2(source, audit / source.name)
        # Local imports are copied as inputs, never taken from an earlier case heap.
        for support in source.parent.glob("*.thy"):
            if support.stem not in forbidden and support != source:
                shutil.copy2(support, audit / support.name)
        (audit / "Workflow_Library_Audit.thy").write_text(
            f'theory Workflow_Library_Audit imports {source.stem} begin\nML \\<open>\n'
            'val thy = \\<^theory>;\n'
            'val own = Theory.nodes_of thy |> filter (fn t => String.isPrefix "QCP_Library_" (Context.theory_long_name t));\n'
            'val _ = if null own then error "Missing library theory coverage" else ();\n'
            'val facts = own |> maps (fn t => Facts.dest_static true (map Global_Theory.facts_of (Theory.parents_of t)) (Global_Theory.facts_of t) |> maps #2) |> map (Thm.transfer thy);\n'
            'val _ = List.app (fn th => if null (Thm_Deps.all_oracles [th]) then () else error "Library oracle dependency") facts;\n'
            '\\<close>\nend\n', encoding="utf-8")
        session = "QCP_Library_" + hashlib.sha256(str(audit).encode()).hexdigest()[:12]
        session_imports = (' sessions ' + ' '.join(json.dumps(name) for name in dependencies) + '\n') if dependencies else ''
        (audit / "ROOT").write_text(f'session {session} = SimpleC_Printer_Interface +\n options [quick_and_dirty=false, threads=1, parallel_proofs=0]\n' + session_imports + ' theories Workflow_Library_Audit\n', encoding="utf-8")
        argv = [*state["backend_options"]["command"], "build", "-v", "-o", "threads=1", "-o", "quick_and_dirty=false",
                "-d", isabelle_path(root / "Isabelle")]
        for ancestor in dependency_directories:
            argv += ["-d", isabelle_path(ancestor)]
        argv += ["-d", isabelle_path(audit), session]
        driver = root / 'Isabelle/CPredInterface/tools/private_build.py'
        argv = [sys.executable, '-B', str(driver), '--output', str(audit / 'private-build'),
                '--timeout', str(budgets[1]), *argv]
        result = run_check(state, argv, label="Isabelle case library", budgets=budgets,
                           report=directory / "library-check.json")
        runtime = audit / 'private-build/runtime.json'
        if runtime.is_file():
            inner = json.loads(runtime.read_text(encoding='utf-8'))
            result['build_runtime'] = inner
            result['runtime'].update({name: inner[name] for name in
                ('queue_seconds', 'execution_seconds', 'preparation_seconds', 'startup_seconds') if name in inner})
            result['runtime']['timing_scope'] = 'private-build'
            from atomic_file import atomic_write_text
            atomic_write_text(directory / 'library-check-runtime.json', json.dumps(result['runtime'], indent=2) + '\n')
    if fingerprint(source) != original:
        return {"status": "failed", "errors": ["case library changed during validation"]}
    if any(not Path(path).is_file() or fingerprint(Path(path)) != sha for path, sha in dependency_inputs.items()):
        return {"status": "failed", "errors": ["Isabelle library session configuration changed during validation"]}
    try:
        after_directories, after_records, _ = library_dependency_directories(state, dependencies)
        if after_directories != dependency_directories or after_records != dependency_records:
            raise ValueError("library strategy ancestors changed during validation")
    except (OSError, ValueError) as error:
        return {"status": "failed", "errors": [str(error)]}
    result["library_sessions"] = dependencies
    result["library_dependency_directories"] = [str(path) for path in dependency_directories]
    result["library_strategy_ancestors"] = dependency_records
    result["library_input_sha256"] = {str(source): original, **dependency_inputs}
    return result
