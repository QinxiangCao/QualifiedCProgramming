"""Isabelle generation, library checks, and dependency preparation.

Task ownership, retries, scheduling and publication authority remain in the
shared controller. This module does not select or claim agents.
"""
from __future__ import annotations

import json
import shutil
import sys
import tempfile
from pathlib import Path

from annotation_refresh import file_contents, publish_file_contents, recover_interrupted_refresh
from controller_state import _formal_case_lib_is_active, _load_state, attempt_paths
from isabelle_backend.tooling import check_library, check_package, fingerprint, run_tool, source_parser
from path_utils import fixed_path_under


PACKAGE_METADATA = ("ROOT", "ISABELLE_FILES.tsv", "ISABELLE_GOALS.tsv", "GENERATION_TOOL.json")
LIBRARY_SUPPORT_RECEIPT = "LIBRARY_SUPPORT_INPUTS.json"


def program_support_files(state: dict, *, local_only=False) -> list[Path]:
    """Collect library and source-annotation imports, excluding proof artifacts."""
    if state.get("task_kind") == "strategy" or "formal_case_lib" not in state["target_files"]:
        return []
    root = Path(state["main_root"])
    library = fixed_path_under(root / state["target_files"]["formal_case_lib"], root, label="case library")
    forbidden = {Path(state["target_files"][key]).stem for key in
                 ("goal_file", "proof_auto_file", "proof_manual_file", "goal_check_file")
                 if key in state["target_files"]}
    active, visited, result = set(), set(), []
    qualified_imports = []

    def visit(path):
        path = fixed_path_under(path, root, label="local library theory")
        if path in active:
            raise ValueError("cyclic local library import: " + path.name)
        if path in visited:
            return
        active.add(path)
        words = [word for word, _, _ in source_parser().tokens(path.read_text(encoding="utf-8"))]
        if (len(words) < 3 or words[0] != "theory" or words[1].strip('"') != path.stem
                or "begin" not in words):
            raise ValueError("local library theory name differs from filename: " + path.name)
        if path != library:
            from isabelle_backend.tooling import proof_safety_errors
            errors = proof_safety_errors(path.read_text(encoding="utf-8"))
            if errors:
                raise ValueError("unsafe local library support: " + "; ".join(errors))
        header = words[:words.index("begin")]
        imports = header[header.index("imports")+1:] if "imports" in header else []
        for word in imports:
            if word in {"keywords", "abbrevs", "uses"}:
                break
            name = word.strip('"')
            if "/" in name or "\\" in name or ":" in name:
                raise ValueError("local library imports require a same-directory theory leaf or registered session: " + name)
            leaf = name.rsplit(".", 1)[-1]
            if leaf in forbidden or leaf.endswith((
                    "_goal", "_goal_check", "_proof_auto", "_proof_manual",
                    "_proof_lib", "_strategy_proof", "_program_proof_lib")):
                raise ValueError("case library support depends on generated proof or contract: " + name)
            if "." not in name:
                candidate = path.parent / (name + ".thy")
                if candidate.exists():
                    visit(candidate)
            elif name not in qualified_imports:
                qualified_imports.append(name)
        active.remove(path)
        visited.add(path)
        if path != library:
            result.append(path)

    if library.is_file():
        visit(library)
    local_sources = set(result)
    from isabelle_backend.tooling import annotation_paths, annotation_tools
    session = state.get("backend_options", {}).get("session")
    local_sources.update(annotation_tools().imported_library_files(
        root, qualified_imports, local_only=True, local_session=session))
    for path in annotation_tools().imported_library_files(
            root, qualified_imports, local_only=local_only, local_session=session):
        visit(path)
    if state["target_files"].get("c_file"):
        annotation_inputs = annotation_paths(state)
        local_sources.update(annotation_tools().annotated_library_files(
            root, annotation_inputs, preferred=(library.parent,), local_only=True,
            local_session=state.get("backend_options", {}).get("session")))
        for path in annotation_tools().annotated_library_files(
                root, annotation_inputs, preferred=(library.parent,), local_only=local_only,
                local_session=state.get("backend_options", {}).get("session")):
            visit(path)
    by_name = {}
    for path in result:
        if path not in local_sources:
            continue
        previous = by_name.setdefault(path.name.casefold(), path)
        if previous != path:
            raise ValueError("local library support file name collision: " + path.name)
    return result


def can_retry_library_import_freeze(state: dict) -> bool:
    """Offer revalidation only for a resolved empty-library import freeze.

    This does not accept a report or replace the run's frozen specification.
    The normal annotation retry retains the owner and rechecks all inputs.
    """
    if (state.get("backend") != "isabelle" or state.get("task_kind", "program") != "program"
            or state.get("phase") != "annotation" or state.get("run_control", {}).get("status") != "active"
            or state.get("formal_case_lib_policy") != "create"
            or state.get("final_candidate") or state.get("final_apply") or state.get("final_apply_transaction")):
        return False
    task = state.get("attempts", {}).get(state.get("current", {}).get("annotation"), {})
    blocker = task.get("blocker", {})
    if (task.get("phase") != "annotation" or task.get("status") != "blocked"
            or blocker.get("failure_class") != "infrastructure"
            or blocker.get("kind") != "isabelle-library-import-freeze"
            or state.get("current_blockers") != [blocker]):
        return False
    for attempt in state.get("attempts", {}).values():
        records = attempt.get("groups", {}).values() if attempt.get("phase") == "vc-proving" else [attempt]
        if any(record.get("status") in {"running", "returned"} for record in records):
            return False
    try:
        from spec_freeze import extract_lib, spec_freeze_findings
        from isabelle_backend.tooling import library_prefix_preserved
        root = Path(state["main_root"])
        source = fixed_path_under(root / state["target_files"]["formal_case_lib"], root, label="case library")
        c_file = fixed_path_under(root / state["target_files"]["c_file"], root, label="C input")
        freeze = state["spec_freeze"]
        before = freeze["baseline"]["lib"]["declarations"]["theory_prefix"]
        after = extract_lib(source.read_text(encoding="utf-8"), backend="isabelle")["declarations"]["theory_prefix"]
        # The old exact-prefix rule must actually be the reported obstacle.
        if json.loads(after)[:len(json.loads(before))] == json.loads(before):
            return False
        return library_prefix_preserved(before, after) and not spec_freeze_findings(
            freeze, c_file=c_file, lib_file=source)
    except (KeyError, TypeError, ValueError, OSError):
        return False


def generate_candidate(state: dict, output: Path) -> dict:
    if state.get("task_kind") == "strategy":
        from isabelle_backend.strategies import generate_strategy_candidate
        return generate_strategy_candidate(state, output)
    from symexec_tooling import _symexec_search_paths, _extra_symexec_flags
    root, target = Path(state["main_root"]), state["target_files"]
    includes, slp = _symexec_search_paths(root, Path(target["c_file"]))
    lib = root / target["formal_case_lib"]
    if lib.is_file():
        shutil.copy2(lib, output / lib.name)
    support = program_support_files(state)
    staged = program_support_files(state, local_only=True)
    support_bytes = {path: path.read_bytes() for path in support}
    for path in staged:
        payload = support_bytes[path]
        if (output / path.name).exists() and (output / path.name).read_bytes() != payload:
            raise ValueError("preserving different local library support: " + path.name)
        (output / path.name).write_bytes(payload)
    if staged:
        (output / LIBRARY_SUPPORT_RECEIPT).write_text(json.dumps([
            {"source": path.relative_to(root).as_posix(), "copy": path.name,
             "sha256": fingerprint(path)} for path in staged], indent=2) + "\n", encoding="utf-8")
    command = [sys.executable, "-B", str(root / "scripts/generate-isabelle.py"), "--input", str(root / target["c_file"]),
               "--output", str(output), "--session", state["backend_options"]["session"],
               "--goal-name", state["case"] + "_goal",
               "--arch", state["backend_options"].get("arch", "32"), "--endian", state["backend_options"].get("endian", "big")]
    for include in includes:
        command += ["--include", str(root / include)]
    for physical, logical in slp:
        for arg in ("-slp", physical, logical):
            command += ["--extra-arg=" + arg]
    for arg in _extra_symexec_flags(Path(target["c_file"]).relative_to("QCP_examples")):
        command += ["--extra-arg=" + arg]
    result = run_tool(state, command, label="Isabelle generation")
    if program_support_files(state) != support or any(
            path.read_bytes() != payload or (path in staged and (not (output / path.name).is_file()
            or (output / path.name).read_bytes() != payload)) for path, payload in support_bytes.items()):
        return {"status": "failed", "errors": ["local library support changed during generation"]}
    result["library_support_input_sha256"] = {str(path): fingerprint(path) for path in support}
    return result


def publication_targets(state: dict) -> dict[str, str]:
    target = state["target_files"]
    files = {key: target[key] for key in ("goal_file", "proof_auto_file", "proof_manual_file", "goal_check_file") if key in target}
    files.update({name.replace('.', '_'): (Path(target["formal_directory"]) / name).as_posix() for name in PACKAGE_METADATA})
    if state.get("task_kind") == "strategy":
        from isabelle_backend.strategies import strategy_support_files, STRATEGY_LAYOUT, STRATEGY_PUBLICATION
        if state["backend_options"].get("strategy_layout") == STRATEGY_LAYOUT:
            files["strategy_task_identity"] = (Path(target["formal_directory"]) / STRATEGY_PUBLICATION).as_posix()
        for index, source in enumerate(strategy_support_files(state, local_only=True)):
            files[f"strategy_support_{index}"] = (Path(target["formal_directory"]) / source.name).as_posix()
    else:
        support = program_support_files(state, local_only=True)
        if support:
            files["library_support_inputs"] = (Path(target["formal_directory"]) / LIBRARY_SUPPORT_RECEIPT).as_posix()
        for index, source in enumerate(support):
            files[f"library_support_{index}"] = (Path(target["formal_directory"]) / source.name).as_posix()
    return files


def library_check(state: dict, task: dict, *, design=False) -> dict:
    root = Path(state["main_root"])
    source = fixed_path_under(root / state["target_files"]["formal_case_lib"], root, label="case library")
    if not _formal_case_lib_is_active(state):
        return {"status": "passed", "skipped": True} if not source.exists() else {"status": "failed", "errors": ["absent case library must remain absent"]}
    return check_library(state, source, attempt_paths(state, task)["directory"] / "library-check")


def refresh_annotation(state: dict, task: dict, *, progress_name=None) -> dict:
    from symexec_tooling import _symexec_search_paths, _extra_symexec_flags
    root, target = Path(state["main_root"]), state["target_files"]
    report = attempt_paths(state, task)["directory"]
    files = publication_targets(state)
    transaction = report / ".isabelle-generated-publication"
    recover_interrupted_refresh(main_root=root, target_files=files, transaction_root=transaction, all_files=True)
    expected = file_contents(root, files)
    inputs = {"c_file": target["c_file"], "library": target["formal_case_lib"]}
    from isabelle_backend.tooling import annotation_paths
    inputs.update({f"source_header_{i}": path.relative_to(root).as_posix() for i, path in enumerate(annotation_paths(state))})
    inputs.update({f"library_support_{index}": path.relative_to(root).as_posix()
                   for index, path in enumerate(program_support_files(state))})
    before = file_contents(root, inputs)
    with tempfile.TemporaryDirectory(prefix=".isa-gen-", dir=root / "reports") as temporary:
        output = Path(temporary)
        result = generate_candidate(state, output)
        if result["status"] != "passed":
            return result
        from isabelle_backend.strategies import stage_dependency_templates
        dependencies = stage_dependency_templates(state, output)
        if dependencies["status"] != "passed":
            return dependencies
        checked = check_package(state, output, mode="goals", report=report / "generated-goals-check.json")
        if checked["status"] != "passed":
            return checked
        current = _load_state(Path(state["run_root"]))
        if current["generation"] != state["generation"] or current["run_control"]["status"] != "active":
            return {"status": "interrupted"}
        if file_contents(root, inputs) != before:
            return {"status": "failed", "errors": ["annotation inputs changed during generation"]}
        payloads = {role: (output / Path(relative).name).read_bytes() for role, relative in files.items()}
        # Existing non-template proofs are never silently discarded by a retry.
        for role in ("proof_auto_file", "proof_manual_file"):
            if expected[role] is not None and expected[role] != payloads[role]:
                body = expected[role].decode("utf-8")
                declarations = source_parser().text_declarations(body)
                if any([word for word, _, _ in source_parser().tokens(body[d["body_start"]:d["end"]])] != ["sorry"] for d in declarations):
                    return {"status": "failed", "errors": ["regeneration preserves edited proofs; review the changed target: " + files[role]]}
        result["publication"] = publish_file_contents(main_root=root, target_files=files, payloads=payloads, transaction=transaction, expected=expected)
        if state.get("strategy_dependencies") != current.get("strategy_dependencies", []):
            from controller_state import _save_state
            _save_state(Path(state["run_root"]), state)
        return result


def prepare_dependencies(args) -> int:
    """Prepare the current backend's parent dependencies and templates."""
    from controller_state import load_run, _save_state, _manual_obligations, _current_files_errors
    from controller_rounds import require_action, derive_actions, new_attempt
    from path_utils import write_json
    state = load_run(args)
    if state.get("backend") != "isabelle":
        raise SystemExit("use dune-build for this Rocq run")
    require_action(state, "prepare-dependencies")
    errors = _current_files_errors(state)
    if errors:
        print(json.dumps({"status": "failed", "errors": errors}))
        return 1
    root = Path(state["main_root"])
    from isabelle_backend.strategies import ensure_dependencies
    dependencies = ensure_dependencies(state)
    if dependencies["status"] != "passed":
        _save_state(Path(state["run_root"]), state)
        print(json.dumps({**dependencies, "next_actions": derive_actions(state)}))
        return 1 if dependencies["status"] == "failed" else 0
    result = check_package(state, root / state["target_files"]["formal_directory"], mode="templates",
                           report=Path(state["report_root"]) / "dependencies-check.json")
    fresh = _load_state(Path(state["run_root"]))
    if fresh["generation"] != state["generation"] or fresh["run_control"]["status"] != "active":
        return 1
    state["dune_preparation"] = {"backend": "isabelle", **result}
    if result["status"] == "passed":
        if _manual_obligations(state)["top_level"]:
            new_attempt(state, "vc-checking")
        else:
            write_json(Path(state["report_root"]) / "group_plan.json", {"groups": []})
            new_attempt(state, "vc-proving")
    _save_state(Path(state["run_root"]), state)
    print(json.dumps({**result, "phase": state["phase"], "next_actions": derive_actions(state)}))
    return 0 if result["status"] == "passed" else 1


def debug_check(state: dict, task: dict) -> dict:
    root = Path(state["main_root"])
    original = root / state["target_files"]["formal_directory"]
    report = attempt_paths(state, task)["directory"]
    with tempfile.TemporaryDirectory(prefix="debug-", dir=report) as temporary:
        copied = Path(temporary)
        for path in original.iterdir():
            if path.is_file() and (path.suffix in {".thy", ".tsv", ".json"} or path.name == "ROOT"):
                shutil.copy2(path, copied / path.name)
        shutil.copy2(attempt_paths(state, task)["debug_manual"], copied / Path(state["target_files"]["proof_manual_file"]).name)
        return check_package(state, copied, mode="templates", report=report / "debug-check.json")
