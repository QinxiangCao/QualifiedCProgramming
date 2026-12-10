"""Version-bound independent strategy tasks in the unified controller."""
from __future__ import annotations

import argparse
import io
import hashlib
import json
import os
import shutil
import tempfile
from contextlib import redirect_stdout
from datetime import datetime
from pathlib import Path

from annotation_refresh import file_contents, publish_file_contents
from controller_state import initialize_run, load_run, _load_state, _save_state, symexec_profile_record
from isabelle_backend.tooling import check_package, check_budgets, fingerprint, strategy_registry_lock, run_tool
from path_utils import fixed_path_under, target_files_for_strategy
from path_utils import write_json

STRATEGY_LAYOUT = "source-tree-v1"
STRATEGY_PUBLICATION = "STRATEGY_TASK.json"


def strategy_publication_record(state):
    options = state["backend_options"]
    return {"format": 1, "run_id": state["run_id"], "version": options["strategy_version"],
            "layout": options["strategy_layout"], "source": state["target_files"]["source_file"],
            "arch": options["arch"], "endian": options["endian"], "session": options["session"]}


def preserve_strategy_proof(state, output, expected):
    """Never replace an edited proof when its formal goal contract changes."""
    support = {role: value for role, value in expected.items()
               if role.startswith("strategy_support_") and value is not None}
    from isabelle_backend.generation import publication_targets
    targets = publication_targets(state) if support else {}
    for role, value in support.items():
        candidate = output / Path(targets[role]).name
        if not candidate.is_file() or candidate.read_bytes() != value:
            raise ValueError("existing strategy support differs from generated input; publication preserved")
    if not any(value is not None for role, value in expected.items()
               if not role.startswith("strategy_support_")):
        return
    if state["backend_options"].get("strategy_layout") != STRATEGY_LAYOUT:
        raise ValueError("strategy output already exists; reuse its controlled task rather than overwrite proofs")
    root = Path(state["main_root"])
    formal = root / state["target_files"]["formal_directory"]
    from isabelle_backend.tooling import annotation_tools
    owner = annotation_tools().strategy_task_record(root, formal)
    if owner is None:
        if (formal / "PUBLIC_STRATEGY_PACKAGE.json").is_file():
            preserve_public_strategy_source(state, formal, output, expected)
            return
        raise ValueError("existing strategy files are not registered to a controlled task; proofs preserved")
    if not isinstance(owner, dict) or not isinstance(owner.get("run_id"), str):
        raise ValueError("invalid strategy publication identity; proofs preserved")
    previous_run = fixed_path_under(root / "verification_runs" / owner["run_id"], root / "verification_runs", label="strategy owner run")
    previous = _load_state(previous_run)
    if owner.get("format") == 2:
        from isabelle_backend.relocation import validate_relocated_owner
        previous_targets = validate_relocated_owner(root, formal, owner, previous)
    else:
        if previous["phase"] != "done" or owner != strategy_publication_record(previous):
            raise ValueError("existing strategy belongs to an unfinished or mismatched task; proofs preserved")
        previous_targets = previous["target_files"]
    if previous_targets != state["target_files"]:
        raise ValueError("strategy target/profile identity differs; proofs preserved")
    if any(previous["backend_options"][key] != state["backend_options"][key] for key in ("arch", "endian", "session")):
        raise ValueError("strategy target/profile identity differs; proofs preserved")
    for key in ("goal_file", "goal_check_file"):
        name = Path(state["target_files"][key]).name
        if expected.get(key) != (output / name).read_bytes():
            review = Path(state["run_root"]) / "strategy-goal-review"
            review.mkdir(parents=True, exist_ok=True)
            for candidate in output.iterdir():
                if candidate.is_file():
                    shutil.copy2(candidate, review / candidate.name)
            raise ValueError("strategy goals changed; existing proofs preserved; review candidate: " + str(review))
    proof = expected.get("proof_manual_file")
    if proof is None:
        raise ValueError("existing strategy proof is missing; publication preserved")
    (output / Path(state["target_files"]["proof_manual_file"]).name).write_bytes(proof)


def preserve_public_strategy_source(state, formal, output, expected):
    """Reuse checked source text, never a historical completion status."""
    public = json.loads((formal / "PUBLIC_STRATEGY_PACKAGE.json").read_text(encoding="utf-8"))
    options = state["backend_options"]
    if (public.get("format") != 1 or public.get("source") != state["target_files"]["source_file"]
            or public.get("arch") != options["arch"] or public.get("endian") != options["endian"]
            or public.get("session") != options["session"]):
        raise ValueError("published strategy source/profile differs; proofs preserved")
    for name, value in public.get("files_sha256", {}).items():
        path = fixed_path_under(formal / name, formal, label="published strategy source")
        if name in ('GENERATION_TOOL.json', 'ISABELLE_FILES.tsv', 'ISABELLE_GOALS.tsv') and not path.exists():
            # These are regenerated inputs, not the published proof source.
            continue
        if not path.is_file() or fingerprint(path) != value:
            raise ValueError("published strategy source changed; proofs preserved: " + name)
    for role in ("goal_file", "goal_check_file"):
        name = Path(state["target_files"][role]).name
        if expected.get(role) != (output / name).read_bytes():
            raise ValueError("published strategy goals changed; proofs preserved")
    proof_name = Path(state["target_files"]["proof_manual_file"]).name
    proof = expected.get("proof_manual_file")
    if proof is None or public.get("files_sha256", {}).get(proof_name) != fingerprint(formal / proof_name):
        raise ValueError("published strategy proof identity missing; proofs preserved")
    (output / proof_name).write_bytes(proof)
    for name in public["files_sha256"]:
        if name.endswith("_proof_lib.thy"):
            destination = output / name
            if destination.exists() and destination.read_bytes() != (formal / name).read_bytes():
                raise ValueError("published strategy helper conflicts with generated input")
            shutil.copy2(formal / name, destination)


def accepted_dependency_directories(state):
    directories = []
    for record in state.get("strategy_dependencies", []):
        child = _load_state(Path(state["main_root"]) / "verification_runs" / record["run_id"])
        if child["phase"] != "done" or child["backend_options"]["strategy_version"] != record["version"] or strategy_input_errors(child):
            raise ValueError("strategy task is not independently complete for current inputs: " + record["identity"])
        directories.append(Path(child["main_root"]) / child["target_files"]["formal_directory"])
    return directories


def template_dependency_directories(state):
    directories = []
    for record in state.get("strategy_dependencies", []):
        child = _load_state(Path(state["main_root"]) / "verification_runs" / record["run_id"])
        errors = strategy_input_errors(child)
        if errors:
            raise ValueError(errors[0])
        directories.append(Path(child["main_root"]) / child["target_files"]["formal_directory"])
    return directories


def dependency_actions(state):
    from controller_rounds import derive_actions
    from controller_invocations import main_action
    actions, pending = [], False
    for record in state.get("strategy_dependencies", []):
        child = _load_state(Path(state["main_root"]) / "verification_runs" / record["run_id"])
        if child["phase"] == "done":
            if strategy_input_errors(child):
                # Refresh the reference through normal input and proof checks;
                # an old completed task cannot repair a replaced publication.
                return [main_action(state, "prepare-dependencies")]
            continue
        pending = True
        if child["phase"] == "intake":
            actions.append(main_action(child, "step"))
        else:
            actions.extend(derive_actions(child))
    return actions if pending else None


def dependency_waiting(state):
    from controller_rounds import waiting
    result = []
    for record in state.get("strategy_dependencies", []):
        child = _load_state(Path(state["main_root"]) / "verification_runs" / record["run_id"])
        result.extend(waiting(child))
    return result


def unchanged_existing_dependency(state, source, args):
    """Keep a valid legacy reference only when both resolved input sets agree."""
    root = Path(state["main_root"])
    for record in state.get("strategy_dependencies", []):
        if Path(record["identity"]).resolve() != source.resolve():
            continue
        child = _load_state(root / "verification_runs" / record["run_id"])
        if child.get("task_kind") != "strategy" or child.get("backend") != "isabelle":
            continue
        options = child["backend_options"]
        if (options.get("strategy_inputs", {}).get("format") != 4
                or options.get("strategy_layout") != STRATEGY_LAYOUT
                or record["version"] != options["strategy_version"]
                or Path(child["main_root"]).resolve() != root.resolve()
                or (root / child["target_files"]["source_file"]).resolve() != source.resolve()
                or any(options[key] != getattr(args, "isabelle_session" if key == "session" else key)
                       for key in ("session", "arch", "endian"))
                or strategy_input_errors(child)):
            continue
        _, current = strategy_inputs(root, source, args.dependency_file, args.include,
                                     arch=args.arch, endian=args.endian)
        _, previous = strategy_inputs(root, source, options["dependency_files"], options["include"],
                                      arch=options["arch"], endian=options["endian"])
        if current == previous and not strategy_input_errors(child):
            return child
    return None


def ensure_dependencies(state, *, directory=None):
    from isabelle_backend.tooling import manifest_rows
    root = Path(state["main_root"])
    rows = manifest_rows(directory or root / state["target_files"]["formal_directory"])
    required = {row[1]: row for row in rows if row[0] == "strategy_source"}
    if not required:
        state["strategy_dependencies"] = []
        return {"status": "passed"}
    records = []
    from symexec_tooling import _symexec_search_paths
    target = state["target_files"]
    includes = state["backend_options"].get("include", [])
    if "c_file" in target:
        includes, _ = _symexec_search_paths(root, Path(target["c_file"]))
    for identity, row in required.items():
        source = fixed_path_under(Path(row[2]), root, label="loaded strategy source")
        if fingerprint(source) != row[3]:
            return {"status":"failed","errors":["loaded strategy source changed: " + identity]}
        args = argparse.Namespace(main_root=str(root),case=source.stem,
            strategy_source=source.relative_to(root).as_posix(),isabelle_session="Strategy_"+source.stem,
            isabelle_command_json=json.dumps(state["backend_options"]["command"]),dependency_file=[],include=includes,
            timestamp=None,max_witnesses_per_group=state["max_witnesses_per_group"],
            max_parallel_group_workers=state["max_parallel_group_workers"],arch=state["backend_options"]["arch"],
            endian=state["backend_options"]["endian"])
        child = unchanged_existing_dependency(state, source, args)
        if child is None:
            captured=io.StringIO()
            with redirect_stdout(captured): init_strategy_run(args)
            initialized=json.loads(captured.getvalue())
            child=_load_state(root/"verification_runs"/initialized["run_id"])
        if child["run_id"]==state["run_id"] or dependency_reaches(child,state["run_id"],set()):
            return {"status":"failed","errors":["cyclic strategy correctness dependency: "+identity]}
        records.append({"identity":identity,"run_id":child["run_id"],"version":child["backend_options"]["strategy_version"]})


    state["strategy_dependencies"] = records
    try:
        accepted_dependency_directories(state)
        return {"status": "passed"}
    except ValueError:
        return {"status": "waiting-for-strategy-proofs", "dependencies": records}


def strategy_action_budget(state, command):
    """Do not truncate independently bounded child checks with a 30m wrapper."""
    if command == "step":
        return 1800
    root = Path(state["main_root"])
    count = 1 + len(state.get("strategy_dependencies", []))


    queue, execution = check_budgets()
    # Include registry admission, per-task preparation, and heap admission waits.
    # This is only an outer safety cap; all inner phase budgets remain enforced.
    return count * (1800 + 1800 + 2 * queue + execution + 60)


def stage_dependency_templates(state, directory):
    """Generate child templates for typing; this never accepts their proofs."""
    from controller_invocations import invocation
    result = ensure_dependencies(state, directory=directory)
    if result["status"] == "failed":
        return result
    root = Path(state["main_root"])
    current = _load_state(Path(state["run_root"]))
    if state.get("strategy_dependencies", []) != current.get("strategy_dependencies", []):
        _save_state(Path(state["run_root"]), state)
    for record in state.get("strategy_dependencies", []):
        child = _load_state(root / "verification_runs" / record["run_id"])
        for phase, command in (("intake", "step"), ("strategy-generation", "prepare-strategy")):
            if child["phase"] == phase:
                call = invocation(child, command)
                checked = run_tool(child, call["argv"], label="Prepare strategy template " + record["identity"],
                                   timeout_seconds=strategy_action_budget(child, command))
                if checked["status"] != "passed":
                    return checked
                child = _load_state(root / "verification_runs" / record["run_id"])
    return {"status": "passed"}


def dependency_blockers(state):
    result = []
    for record in state.get("strategy_dependencies", []):
        child = _load_state(Path(state["main_root"]) / "verification_runs" / record["run_id"])
        errors = strategy_input_errors(child)
        result.extend({"failure_class": "strategy-input", "strategy": record["identity"], "message": error} for error in errors)
        result.extend({**item, "strategy": record["identity"], "strategy_run": child["run_id"]} for item in child["current_blockers"])
        for task in child["attempts"].values():
            for current in [task, *task.get("groups", {}).values()]:
                if current.get("status") == "blocked" and current.get("blocker"):
                    result.append({**current["blocker"], "strategy": record["identity"], "strategy_run": child["run_id"]})
    return result


def dependency_reaches(state, run_id, visited):
    if state["run_id"] in visited:
        return False
    visited.add(state["run_id"])
    for record in state.get("strategy_dependencies", []):
        if record["run_id"] == run_id:
            return True
        child = _load_state(Path(state["main_root"]) / "verification_runs" / record["run_id"])
        if dependency_reaches(child, run_id, visited):
            return True
    return False


def parsed_strategy_sources(root, source, includes, *, arch, endian):
    """Read the native frontend's dependency manifest, without publishing files."""
    from isabelle_backend.process import run_contained_process
    binary = root / ("bin/windows/StrategyCheck.exe" if os.name == "nt" else "bin/linux/StrategyCheck")
    if not binary.is_file():
        raise ValueError("missing strategy dependency scanner: " + str(binary))
    before = fingerprint(source)
    with tempfile.TemporaryDirectory(prefix="qcp-strategy-inputs-") as temporary:
        output = Path(temporary)
        command = [str(binary), "--input-file=" + str(source),
                   "--isabelle-output-dir=" + str(output),
                   "--isabelle-session=Strategy_Input_Discovery", "--arch=" + arch,
                   "--endian=" + endian]
        for relative in includes:
            directory = fixed_path_under(root / relative, root, label="strategy include directory")
            if not directory.is_dir():
                raise ValueError("missing strategy include directory: " + str(directory))
            command.append("-I" + str(directory))
        result = run_contained_process(command, cwd=root, timeout_seconds=check_budgets()[1])
        if result.returncode or result.cleanup_incomplete or getattr(result, "cancelled", False):
            raise ValueError("strategy dependency discovery failed: " + result.stdout + result.stderr)
        manifest = output / "ISABELLE_GOALS.tsv"
        rows = [line.split("\t") for line in manifest.read_text(encoding="utf-8").splitlines()]
        files = {source}
        for row in rows:
            if row[0] != "input_dependency":
                continue
            if len(row) != 3:
                raise ValueError("invalid parsed strategy dependency")
            path = fixed_path_under(Path(row[1]), root, label="parsed strategy dependency")
            if not path.is_file() or fingerprint(path) != row[2]:
                raise ValueError("parsed strategy dependency changed: " + str(path))
            files.add(path)
        if fingerprint(source) != before:
            raise ValueError("strategy source changed during dependency discovery")
        return sorted(files)


def strategy_inputs(root: Path, source: Path, dependencies, includes, *, arch, endian,
                    layout=STRATEGY_LAYOUT, input_format=None):
    from isabelle_backend.tooling import annotation_tools
    if input_format is None:
        input_format = 3 if layout == "versioned-v1" else 5
    if input_format not in (3, 4, 5):
        raise ValueError("unsupported strategy input format")
    headers = (parsed_strategy_sources(root, source, includes, arch=arch, endian=endian)
               if input_format == 5 else
               annotation_tools().source_dependencies(source, [root / p for p in includes]))
    if input_format == 5:
        # Empty included headers have no translated commands and hence no native
        # manifest row. Retain the declared include closure as well.
        headers = sorted(set(headers) | set(annotation_tools().source_dependencies(
            source, [root / p for p in includes])))
    files = set(headers)
    files.update(annotation_tools().annotated_library_files(root, headers))
    for relative in dependencies:
        files.add(fixed_path_under(root / relative, root, label="strategy dependency"))
    for relative in includes:
        directory = fixed_path_under(root / relative, root, label="strategy include directory")
        if not directory.is_dir():
            raise ValueError("missing strategy include directory: " + str(directory))
        if input_format in (3, 4):
            files.update(fixed_path_under(p, root, label="strategy header") for p in directory.rglob("*.h"))
    hashes = {str(path.relative_to(root)): fingerprint(path) for path in sorted(files)}
    # Production dependencies use the same checkout as the controller and checker.
    isa = Path(__file__).resolve().parents[4] / "Isabelle"
    inventory = isa / "integration/PRODUCTION_THEORIES.json"
    if inventory.is_file():
        for row in json.loads(inventory.read_text(encoding="utf-8"))["theories"]:
            hashes["@production/" + row["path"]] = fingerprint(isa / row["path"])
    for name in ("ROOTS", "afp.lock.json", "CPredInterface/ROOT"):
        hashes["@production/" + name] = fingerprint(isa / name)
    binary = root / ("bin/windows/StrategyCheck.exe" if os.name == "nt" else "bin/linux/StrategyCheck")
    if binary.is_file():
        hashes["@generator/StrategyCheck"] = fingerprint(binary)
    for directory in isa.iterdir():
        if directory.is_dir() and not directory.name.startswith('.') and directory.name not in {"examples", "context_closeout", "declaration_audit"}:
            for path in directory.rglob("*.ML"):
                if "maintenance" in path.relative_to(isa).parts:
                    continue
                hashes["@production/" + path.relative_to(isa).as_posix()] = fingerprint(path)
    payload = {"format": input_format, "arch": arch, "endian": endian, "inputs": hashes}
    if layout != "versioned-v1":
        payload["strategy_layout"] = layout
    return payload, hashlib.sha256(json.dumps(payload, sort_keys=True).encode()).hexdigest()


def init_strategy_run(args):
    root = Path(args.main_root).resolve()
    source = fixed_path_under(root / args.strategy_source, root, label="strategy source")
    if args.max_witnesses_per_group < 1 or args.max_parallel_group_workers < 1:
        raise SystemExit("group limits must be positive")
    inputs, version = strategy_inputs(root, source, args.dependency_file, args.include, arch=args.arch, endian=args.endian)
    target = target_files_for_strategy(source.relative_to(root).as_posix(), args.case, version)
    raw = args.isabelle_command_json or os.environ.get("QCP_ISABELLE_COMMAND", '["isabelle"]')
    command = json.loads(raw)
    if not isinstance(command, list) or not command or not all(isinstance(value, str) and value for value in command):
        raise SystemExit("Isabelle command must be a nonempty JSON argv array")
    args.backend = "isabelle"
    options = {"input_mode": "source-annotations", "command": command,
               "session": args.isabelle_session or ("Strategy_" + args.case), "arch": args.arch, "endian": args.endian,
               "strategy_version": version, "strategy_layout": STRATEGY_LAYOUT,
               "strategy_inputs": inputs, "dependency_files": args.dependency_file, "include": args.include}
    cache = root / ".tmp/isabelle-strategy-tasks.json"
    with strategy_registry_lock(root):
        registry = json.loads(cache.read_text(encoding="utf-8")) if cache.is_file() else {}
        if version in registry:
            previous = _load_state(root / "verification_runs" / registry[version])
            if previous["backend_options"]["strategy_version"] != version or strategy_input_errors(previous):
                raise ValueError("strategy registry refers to a mismatched controlled task")
            if previous["backend_options"]["session"] != options["session"]:
                raise ValueError("strategy version is registered with a different session")
            print(json.dumps({"run_id": previous["run_id"], "run_root": previous["run_root"], "report_root": previous["report_root"], "reused": True}))
            return 0
        for run_id in set(registry.values()):
            previous = _load_state(root / "verification_runs" / run_id)
            if (previous["target_files"]["formal_directory"] == target["formal_directory"]
                    and previous["phase"] != "done"):
                raise ValueError("strategy destination is owned by an unfinished task: " + run_id)
        captured = io.StringIO()
        with redirect_stdout(captured):
            code = initialize_run(args, main_root=root, target_files=target, run_timestamp=args.timestamp or datetime.now().strftime("%Y%m%d%H%M%S"),
                formal_case_lib_policy="absent", problem_context={}, spec_freeze=None,
                profile=symexec_profile_record(), backend_options=options, task_kind="strategy")
        result = json.loads(captured.getvalue())
        registry[version] = result["run_id"]
        write_json(cache, registry)
        print(json.dumps(result))
        return code


def strategy_input_errors(state):
    if state.get("task_kind") != "strategy":
        return []
    root, options = Path(state["main_root"]), state["backend_options"]
    try:
        _, version = strategy_inputs(root, root / state["target_files"]["source_file"], options["dependency_files"], options["include"], arch=options["arch"], endian=options["endian"],
            layout=options.get("strategy_layout", "versioned-v1"),
            input_format=options.get("strategy_inputs", {}).get("format", 3 if "strategy_layout" not in options else 4))
        if version != options["strategy_version"]:
            return ["strategy inputs changed; initialize or select the current version task"]
        directory = root / state["target_files"]["formal_directory"]
        if state["phase"] not in {"intake", "strategy-generation"}:
            if options.get("strategy_layout") == STRATEGY_LAYOUT:
                from isabelle_backend.tooling import annotation_tools
                if annotation_tools().strategy_task_record(root, directory) != strategy_publication_record(state):
                    return ["strategy formal files belong to a different or unregistered task version"]
            for source in strategy_support_files(state, local_only=True):
                copy = fixed_path_under(directory / source.name, root, label="published strategy support")
                if not copy.is_file() or copy.read_bytes() != source.read_bytes():
                    return ["strategy support copy differs from its registered input: " + source.name]
        return []
    except (ValueError, OSError) as exc:
        return [str(exc)]


def strategy_support_files(state, *, local_only=False):
    """Stage only explicitly registered theory inputs, with unique file names."""
    root = Path(state["main_root"])
    reserved = {Path(value).name.casefold() for key, value in state["target_files"].items()
                if key.endswith("_file")}
    names, files = set(), []
    from isabelle_backend.tooling import annotation_paths, annotation_tools
    discovered = annotation_tools().annotated_library_files(
        root, annotation_paths(state), local_only=local_only,
        local_session=state["backend_options"].get("session"))
    shared = (set(annotation_tools().annotated_library_files(root, annotation_paths(state))) - set(discovered)) if local_only else set()
    paths = list(dict.fromkeys([root / p for p in state["backend_options"].get("dependency_files", [])] + discovered))
    for relative in paths:
        source = fixed_path_under(root / relative, root, label="strategy support input")
        if source in shared: continue
        if source.suffix != ".thy":
            continue
        name = source.name.casefold()
        if name in reserved or name in names:
            raise ValueError("strategy support file name collision: " + source.name)
        if name.endswith(("_goal.thy", "_proof_auto.thy", "_proof_manual.thy", "_goal_check.thy", "_proof_lib.thy")):
            raise ValueError("strategy support cannot be a generated case proof or contract: " + source.name)
        names.add(name)
        files.append(source)
    return files


def generate_strategy_candidate(state, output):
    root, options = Path(state["main_root"]), state["backend_options"]
    supports = strategy_support_files(state, local_only=True)
    output = Path(output)
    output.mkdir(parents=True, exist_ok=True)
    for source in supports:
        destination = output / source.name
        if destination.exists() and destination.read_bytes() != source.read_bytes():
            raise ValueError("preserving different strategy support copy: " + str(destination))
        shutil.copy2(source, destination)
    command = [os.sys.executable, "-B", str(root / "scripts/generate-isabelle.py"), "--kind", "strategy",
               "--input", str(root / state["target_files"]["source_file"]),
               "--output", str(output), "--session", options["session"], "--arch", options["arch"], "--endian", options["endian"]]
    for include in options["include"]:
        command += ["--include", str(root / include)]
    result = run_tool(state, command, label="Isabelle strategy generation")
    if result["status"] == "passed" and options.get("strategy_layout") == STRATEGY_LAYOUT:
        write_json(output / STRATEGY_PUBLICATION, strategy_publication_record(state))
    return result


def prepare_strategy(args):
    from controller_rounds import require_action, derive_actions
    from isabelle_backend.locks import file_mutex
    state = load_run(args)
    require_action(state, "prepare-strategy")
    report = fixed_path_under(Path(state["report_root"]), Path(state["main_root"]),
                              label="strategy report directory")
    queue, _ = check_budgets()
    with file_mutex(report / ".strategy-prepare.lock", timeout=queue):
        current = load_run(args)
        if current["run_control"]["status"] != "active":
            print(json.dumps({"status": "failed", "errors": ["strategy run is not active"]}))
            return 1
        if current["phase"] != "strategy-generation":
            if current["phase"] not in {"dependencies", "vc-checking", "vc-proving",
                                        "final-apply", "final-check", "done"}:
                raise ValueError("strategy preparation did not advance to a generated package")
            errors = strategy_input_errors(current)
            if errors:
                print(json.dumps({"status": "failed", "errors": errors}))
                return 1
            # Another caller completed this same preparation while we waited.
            # This reports generation only, not strategy proof completion.
            print(json.dumps({"status": "passed", "already_prepared": True,
                              "next_actions": derive_actions(current)}))
            return 0
        return _prepare_strategy_locked(args, current)


def _prepare_strategy_locked(args, state):
    from controller_rounds import derive_actions
    from isabelle_backend.generation import publication_targets
    errors = strategy_input_errors(state)
    if errors:
        print(json.dumps({"status": "failed", "errors": errors}))
        return 1
    root = Path(state["main_root"])
    targets = publication_targets(state)
    expected = file_contents(root, targets)
    report = Path(state["report_root"])
    with tempfile.TemporaryDirectory(prefix=".strategy-gen-", dir=root / "reports") as temporary:
        output = Path(temporary)
        result = generate_strategy_candidate(state, output)
        if result["status"] != "passed":
            print(json.dumps(result))
            return 1
        result = stage_dependency_templates(state, output)
        if result["status"] != "passed":
            print(json.dumps(result))
            return 1
        result = check_package(state, output, mode="goals", report=report / "strategy-goals-check.json")
        if result["status"] != "passed":
            print(json.dumps(result))
            return 1
        try:
            preserve_strategy_proof(state, output, expected)
        except (ValueError, OSError) as exc:
            print(json.dumps({"status": "failed", "errors": [str(exc)]}))
            return 1
        payloads = {role: (output / Path(relative).name).read_bytes() for role, relative in targets.items()}
        publish_file_contents(main_root=root, target_files=targets, payloads=payloads, transaction=report / ".strategy-publication", expected=expected)
    fresh = _load_state(Path(state["run_root"]))
    if fresh["generation"] != state["generation"] or fresh["run_control"]["status"] != "active":
        return 1
    state["phase"] = "dependencies"
    _save_state(Path(state["run_root"]), state)
    print(json.dumps({"status": "passed", "next_actions": derive_actions(state)}))
    return 0
