"""Role acceptance checks. Owner lifecycle and state transitions live elsewhere."""
from __future__ import annotations

from pathlib import Path

from annotation_design import annotation_plan_errors
from annotation_refresh import file_contents
from controller_state import (
    GENERATED_KEYS, _archive_annotation_stage, _formal_case_lib_is_active, _json_load, _manual_obligations, attempt_paths,
)
from file_integrity import _lexical_regular_file_snapshot, _snapshot_text
from group_plan_utils import group_entries_from_plan
from proof_manual_utils import coq_token_text, lemma_proof_parts, manual_vc_index, parse_manual
from spec_freeze import extract_spec_surface, spec_freeze_findings


def _failure(errors: list[str]) -> dict:
    return {"status": "failed", "errors": errors, "recoverable": True}


def _manual_signature(text: str) -> tuple:
    manual = parse_manual(text)
    declarations = []
    for lemma in manual.lemmas:
        statement, proof, trailing = lemma_proof_parts(lemma)
        tokens = coq_token_text(proof).splitlines()
        retained, index = [], 0
        while index < len(tokens):
            if tokens[index:index + 2] == ["Show", "."]:
                index += 2
            else:
                retained.append(tokens[index])
                index += 1
        declarations.append((lemma["name"], coq_token_text(statement), tuple(retained), coq_token_text(trailing)))
    return coq_token_text(manual.prelude), tuple(declarations)


def debug_manual_errors(state: dict, task: dict) -> list[str]:
    root = Path(state["main_root"])
    source = state["target_files"]["proof_manual_file"]
    debug = attempt_paths(state, task)["debug_manual"]
    raw = _snapshot_text(_lexical_regular_file_snapshot(root=root, relative=source, label="canonical manual"), label="canonical manual")
    copied = _snapshot_text(_lexical_regular_file_snapshot(root=root, relative=debug.relative_to(root).as_posix(), label="debug manual"), label="debug manual")
    if state.get("backend") == "isabelle":
        from isabelle_backend.tooling import source_parser
        parser = source_parser()
        if [t[0] for t in parser.tokens(raw)] != [t[0] for t in parser.tokens(copied) if t[0] != "print_state"]:
            return ["Isabelle debug manual may only add print_state commands"]
        return []
    if _manual_signature(raw) != _manual_signature(copied):
        return ["VC debug manual may only add Show commands inside proof bodies"]
    return []


def _annotation_obligations(state: dict) -> dict:
    """Index current identities, including goals moved to generated auto output.

    This is comparison bookkeeping, not proof acceptance. Manual grouping stays
    unchanged and the complete generated proof family is checked at publication.
    """
    manual = _manual_obligations(state)
    snapshot = _lexical_regular_file_snapshot(
        root=Path(state["main_root"]),
        relative=state["target_files"]["proof_auto_file"],
        label="current generated auto proof",
    )
    if snapshot.get("state") == "missing":
        return manual
    if state.get("backend") == "isabelle":
        from isabelle_backend.tooling import manual_index
        automatic = manual_index(Path(state["main_root"]) / state["target_files"]["proof_auto_file"], role="primary-auto")
    else:
        automatic = manual_vc_index(_snapshot_text(snapshot, label="current generated auto proof"))
    return {**manual, "by_name": {**automatic["by_name"], **manual["by_name"]}}


def annotation_accept(state: dict, task: dict) -> dict:
    from controller_tools import library_check, refresh_annotation
    paths = attempt_paths(state, task)
    plan = _json_load(paths["plan"])
    errors = annotation_plan_errors(plan)
    root, target = Path(state["main_root"]), state["target_files"]
    freeze = spec_freeze_findings(state.get("spec_freeze"), c_file=root / target["c_file"],
                                 lib_file=root / target["formal_case_lib"])
    errors.extend(f"frozen specification changed: {item}" for item in freeze)
    if errors:
        return _failure(errors)
    generated = refresh_annotation(state, task, progress_name="symexec-progress-acceptance.json")
    if generated["status"] != "passed":
        return generated
    errors = annotation_plan_errors(plan, failed_vcs=task["failed_vcs"], current_vcs=_annotation_obligations(state))
    if errors:
        return _failure(errors)
    files = {role: target[role] for role in ("c_file", "formal_case_lib", *GENERATED_KEYS)}
    if state.get("backend") == "isabelle":
        from isabelle_backend.generation import publication_targets
        files.update(publication_targets(state))
        from isabelle_backend.tooling import annotation_paths
        files.update({f"annotation_source_{i}":path.relative_to(root).as_posix()
                      for i,path in enumerate(annotation_paths(state))})
    checked_inputs = file_contents(root, files)
    library = library_check(state, task)
    if library["status"] != "passed":
        return library
    if file_contents(root, files) != checked_inputs:
        return _failure(["annotation inputs changed during library validation"])
    _archive_annotation_stage(state, task, "after")
    if file_contents(root, files) != checked_inputs:
        return _failure(["annotation inputs changed before acceptance"])
    record = state.get("spec_freeze")
    if record and (record["baseline"] is None or state.get("backend") == "isabelle"):
        record["baseline"] = extract_spec_surface(root / target["c_file"], root / target["formal_case_lib"])
        if state.get("backend") == "isabelle":
            from spec_freeze import isabelle_annotation_entries
            from isabelle_backend.tooling import annotation_paths
            record["isabelle_annotations"] = {str(path):isabelle_annotation_entries(path)
                                               for path in annotation_paths(state)}
    return {"status": "passed"}


def vc_accept(state: dict, task: dict) -> dict:
    errors = debug_manual_errors(state, task)
    if errors:
        return _failure(errors)
    plan = _json_load(attempt_paths(state, task)["group_plan"])
    groups = group_entries_from_plan(_manual_obligations(state), plan)
    for group in groups:
        if len(group["witnesses"]) > state["max_witnesses_per_group"]:
            errors.append(f"group {group['id']} exceeds the witness limit")
        if group["helpers"]:
            if state.get("backend") == "isabelle":
                # Isabelle helpers have a separate controller-created theory.
                # validate_group enforces its seed imports, lemma-only surface,
                # owner suffix and completed proofs; kernel acceptance audits
                # all its facts. The case library remains read-only.
                suffix = group["helper_namespace"]["suffix"]
                if any(not helper["name"].endswith(suffix) for helper in group["helpers"]):
                    errors.append("Isabelle helper is outside its controlled group namespace")
            elif not _formal_case_lib_is_active(state):
                errors.append("helpers require an active case library")
    return _failure(errors) if errors else {"status": "passed"}
