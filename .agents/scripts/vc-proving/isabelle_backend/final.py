"""Recoverable Isabelle publication and independent current-file completion check."""
from __future__ import annotations

import json
import shutil
import tempfile
from pathlib import Path

from annotation_refresh import file_contents, publish_file_contents, rollback_publication
from controller_state import _append_event, _load_state, _save_state, _utc, load_run
from isabelle_backend.tooling import check_package, fingerprint
from path_utils import fixed_path_under


def checkpoint(state):
    current = _load_state(Path(state["run_root"]))
    if current["generation"] != state["generation"] or current["run_control"]["status"] != "active":
        raise ValueError("run changed during Isabelle final check")
    return current


def publication(state):
    record = state["final_apply_transaction"]
    return Path(state["report_root"]) / "final-check/isabelle-publication", record["targets"]


def publication_fingerprint(root, relative):
    payload = file_contents(root, {"file": relative})["file"]
    return None if payload is None else fingerprint(root / relative)


def rollback(state):
    if not state.get("final_apply_transaction"):
        return
    transaction, targets = publication(state)
    if transaction.exists():
        rollback_publication(main_root=Path(state["main_root"]), target_files=targets, transaction=transaction)
        shutil.rmtree(transaction)
    state.pop("final_apply_transaction", None)
    state["final_apply"] = None


def failure(state, error):
    state = _load_state(Path(state["run_root"]))
    state["current_blockers"] = [{"failure_class": "final-check", "message": str(error)}]
    _save_state(Path(state["run_root"]), state)
    print(json.dumps({"status": "failed", "errors": [str(error)]}))
    return 1


def can_retry_final_apply(state):
    """A retry schedules full validation; it never accepts a proof or publishes."""
    candidate = state.get("final_candidate") or {}
    task = state.get("attempts", {}).get(candidate.get("round"), {})
    return (state.get("backend") == "isabelle" and state.get("phase") == "final-apply"
            and state.get("run_control", {}).get("status") == "active"
            and bool(state.get("current_blockers"))
            and all(b.get("failure_class") == "final-check" for b in state["current_blockers"])
            and not state.get("final_apply_transaction") and not state.get("final_apply")
            and state.get("current", {}).get("vc-proving") == candidate.get("round")
            and task.get("phase") == "vc-proving"
            and task.get("status") == "accepted"
            and all(g.get("status") == "accepted" for g in task.get("groups", {}).values())
            and not any(t.get("status") in {"running", "returned"}
                        or any(g.get("status") in {"running", "returned"} for g in t.get("groups", {}).values())
                        for t in state.get("attempts", {}).values()))


def retry_final_apply(args):
    """Explicitly retry the complete Isabelle publication check after failure."""
    from controller_rounds import require_action, derive_actions
    state = load_run(args)
    require_action(state, "retry-final-apply")
    if not can_retry_final_apply(state) or not args.reason.strip():
        raise SystemExit("final-apply retry requires an accepted candidate, no active publication, and a reason")
    blockers = list(state["current_blockers"])
    _append_event(Path(state["run_root"]), state, "final-apply-retry-requested",
                  reason=args.reason, previous_blockers=blockers)
    state["current_blockers"] = []
    _save_state(Path(state["run_root"]), state)
    print(json.dumps({"status": "retry-prepared", "next_actions": derive_actions(state)}))
    return 0


def final_apply(args):
    from controller_rounds import require_action
    from controller_proving import _context
    from isabelle_backend.proving import merge
    state = load_run(args)
    require_action(state, "final-apply")
    try:
        if state.get("final_apply_transaction"):
            rollback(state)
            _save_state(Path(state["run_root"]), state)
        task = state["attempts"][state["final_candidate"]["round"]]
        context = _context(state, task)
        merged = merge(context)
        if merged["status"] != "passed":
            return failure(state, merged)
        candidate = Path(merged["directory"])
        check = check_package(state, candidate, mode="strict" if state.get("task_kind") == "strategy" else "project", report=context.report_directory / "final-apply-check.json")
        state = checkpoint(state)
        if check["status"] != "passed":
            return failure(state, check)
        target = state["target_files"]
        roles = {"proof_manual_file": target["proof_manual_file"]}
        for index, name in enumerate(merged["candidate"]["helpers"]):
            roles[f"helper_{index}"] = (Path(target["formal_directory"]) / name).as_posix()
        removed = set(merged["candidate"].get("removed_helpers", []))
        for index, name in enumerate(sorted(removed)):
            roles[f"removed_helper_{index}"] = (Path(target["formal_directory"]) / name).as_posix()
        originals = file_contents(Path(state["main_root"]), roles)
        # Goal, auto, case library and manifests must still be the exact checked inputs.
        for name, expected in context.files.items():
            source = Path(state["main_root"]) / target["formal_directory"] / name
            if source.read_bytes() != expected:
                raise ValueError("canonical input changed before publication: " + str(source))
        payloads = {role: None if Path(relative).name in removed else (candidate / Path(relative).name).read_bytes()
                    for role, relative in roles.items()}
        state["final_apply_transaction"] = {"targets": roles, "status": "prepared"}
        _save_state(Path(state["run_root"]), state)
        transaction, _ = publication(state)
        publish_file_contents(main_root=Path(state["main_root"]), target_files=roles, payloads=payloads,
                              transaction=transaction, expected=originals, keep_backup=True)
        state = checkpoint(state)
        state["final_apply_transaction"]["status"] = "applied"
        state["final_apply"] = {"status": "applied", "applied_at": _utc(), "files": list(roles.values()),
                                "sha256": {role: publication_fingerprint(Path(state["main_root"]), relative) for role, relative in roles.items()}}
        state["phase"] = "final-check"
        state["current_blockers"] = []
        _save_state(Path(state["run_root"]), state)
        print(json.dumps({"status": "passed", "files": list(roles.values())}))
        return 0
    except (ValueError, OSError) as exc:
        try:
            rollback(state)
            _save_state(Path(state["run_root"]), state)
        except (ValueError, OSError) as conflict:
            return failure(state, str(exc) + "; recovery conflict: " + str(conflict))
        return failure(state, exc)


def final_check(args):
    return complete(args, cleanup_only=False)


def cleanup_generated(args):
    """Recheck a completed Isabelle package, then archive its generation metadata."""
    return complete(args, cleanup_only=True)


def complete(args, *, cleanup_only):
    from controller_rounds import require_action
    from isabelle_backend.generation import generate_candidate, LIBRARY_SUPPORT_RECEIPT
    from spec_freeze import spec_freeze_findings
    state = load_run(args)
    if cleanup_only:
        if state.get('backend') != 'isabelle' or state['phase'] != 'done':
            raise ValueError('cleanup-generated requires a completed Isabelle run')
    else:
        require_action(state, "final-check")
    root, target = Path(state["main_root"]), state["target_files"]
    report = Path(state["report_root"]) / "final-check"
    report.mkdir(parents=True, exist_ok=True)
    try:
        from isabelle_backend.metadata_cleanup import recover, cleanup
        from package_replay import snapshot
        recover(state)
        expected_package = snapshot(root / target['formal_directory'])
        transaction, targets = publication(state)
        for role, relative in targets.items():
            if publication_fingerprint(root, relative) != state["final_apply"]["sha256"][role]:
                raise ValueError("published proof was externally edited: " + relative)
        findings = (spec_freeze_findings(state.get("spec_freeze"), c_file=root / target["c_file"], lib_file=root / target["formal_case_lib"])
                    if state.get("task_kind") != "strategy" else [])
        if findings:
            raise ValueError("frozen specification changed: " + str(findings))
        with tempfile.TemporaryDirectory(prefix="replay-", dir=report) as temporary:
            replay = Path(temporary)
            generated = generate_candidate(state, replay)
            if generated["status"] != "passed":
                raise ValueError(str(generated))
            if "proof_manual_file" in target:
                from controller_proving import _context
                from isabelle_backend.proving import check_fresh_manual, task_helper_theory
                task = state["attempts"][state["final_candidate"]["round"]]
                context = _context(state, task)
                manual = Path(target["proof_manual_file"])
                check_fresh_manual((replay / manual.name).read_text(encoding="utf-8"),
                                   (root / manual).read_text(encoding="utf-8"),
                                   groups=context.groups, helper=task_helper_theory(state, task),
                                   goal=Path(target["goal_file"]).stem)
            for role in ("goal_file", "proof_auto_file", "goal_check_file"):
                if role not in target:
                    continue
                path = root / target[role]
                if path.read_bytes() != (replay / path.name).read_bytes():
                    raise ValueError("current C/configuration no longer generates the published contract: " + role)
            for name in ("ROOT", "ISABELLE_GOALS.tsv"):
                from package_replay import materialize
                current = materialize(root / target['formal_directory']) if name != 'ROOT' else root / target['formal_directory']
                if (current / name).read_bytes() != (replay / name).read_bytes():
                    raise ValueError("generation identity changed: " + name)
            original_support = materialize(root / target["formal_directory"]) / LIBRARY_SUPPORT_RECEIPT
            replay_support = replay / LIBRARY_SUPPORT_RECEIPT
            if original_support.exists() or replay_support.exists():
                if (not original_support.is_file() or not replay_support.is_file()
                        or original_support.read_bytes() != replay_support.read_bytes()):
                    raise ValueError("case library support identity changed")
        checked = check_package(state, root / target["formal_directory"], mode="strict" if state.get("task_kind") == "strategy" else "project", report=report / ("cleanup-validation.json" if cleanup_only else "project-check.json"))
        state = checkpoint(state)
        if checked["status"] != "passed":
            raise ValueError(str(checked))
        removed = cleanup(state, expected_package, checked)
        if cleanup_only:
            print(json.dumps({'status': 'passed', 'removed': removed, 'phase': 'done'}))
            return 0
        status = "strategy-independently-proved" if state.get("task_kind") == "strategy" else "qcp-complete-with-external-auto-trust"
        state["final_check"] = {"status": "passed", "checked_at": _utc(), "proof_status": status,
                                "report": str(report / "project-check.json")}
        state["phase"] = "done"
        state["current_blockers"] = []
        state["finished_at"] = _utc()
        _save_state(Path(state["run_root"]), state)
        print(json.dumps({"status": "passed", "phase": "done", "proof_status": status}))
        return 0
    except (ValueError, OSError) as exc:
        if cleanup_only:
            print(json.dumps({'status': 'failed', 'errors': [str(exc)]}))
            return 1
        try:
            recover(state, force=True)
            rollback(state)
            state["phase"] = "final-apply"
            _save_state(Path(state["run_root"]), state)
        except (ValueError, OSError) as conflict:
            return failure(state, str(exc) + "; recovery conflict: " + str(conflict))
        return failure(state, exc)
