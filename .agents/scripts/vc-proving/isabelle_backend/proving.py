"""Isabelle proof-copy preparation, span validation and deterministic merging."""
from __future__ import annotations

import json
import tempfile
from dataclasses import dataclass
from pathlib import Path

from atomic_file import atomic_write_bytes, atomic_write_text
from file_integrity import _lexical_regular_file_snapshot
from group_plan_utils import group_entries_from_plan
from isabelle_backend.tooling import edit_errors, manual_index, proof_safety_errors, source_parser
from path_utils import fixed_path_under, slug


@dataclass
class IsabelleProvingContext:
    state: dict
    main_root: Path
    run_root: Path
    round_id: str
    directory: Path
    report_directory: Path
    proof_manual: Path
    formal_case_lib: Path
    groups: list
    files: dict
    library: str | None
    backend: str = "isabelle"


def add_imports(text: str, theories: list[str]) -> str:
    tokens = source_parser().tokens(text)
    begin = next(start for token, start, _ in tokens if token == "begin")
    prefix = [token for token, start, _ in source_parser().tokens(text) if start < begin]
    theories = list(dict.fromkeys(name for name in theories if name not in prefix))
    if not theories:
        return text
    return text[:begin] + "\n  " + " ".join(theories) + "\n" + text[begin:]


def helper_seed(name: str, goal: str) -> str:
    return f"theory {name} imports {goal} begin\n\nend\n"


def empty_helper(text: str, name: str, goal: str) -> bool:
    words = [token[1:-1] if token.startswith('"') and token.endswith('"') else token
             for token, _, _ in source_parser().tokens(text)]
    return words == ["theory", name, "imports", goal, "begin", "end"]


def replace_helper_import(text: str, helper: str, goal: str) -> str:
    tokens = source_parser().tokens(text)
    start = next((i for i, (token, _, _) in enumerate(tokens) if token == "imports"), None)
    if start is None:
        return text
    stop = next(i for i in range(start + 1, len(tokens))
                if tokens[i][0] in {"begin", "keywords", "abbrevs"})
    imports = tokens[start + 1:stop]
    present = any(token.strip('"') == goal for token, _, _ in imports)
    edits = []
    for token, left, right in imports:
        if token.strip('"') == helper:
            edits.append((left, right, "" if present else goal))
            present = True
    for left, right, replacement in reversed(edits):
        text = text[:left] + replacement + text[right:]
    return text


def new_helper_theory(state: dict) -> str:
    """Choose one stable helper owner before preparing any proof copies."""
    case = state["case"]
    if state.get("task_kind") == "strategy":
        return case + "_strategy_proof_lib"
    default = case + "_proof_lib"
    for dependency in state.get("strategy_dependencies", []):
        root = Path(state["main_root"])
        path = fixed_path_under(root / "reports" / dependency["run_id"] / "controller_state.json",
                                root, label="strategy helper identity")
        child = json.loads(path.read_text(encoding="utf-8"))
        for task in child["attempts"].values():
            if task["phase"] == "vc-proving" and task.get(
                    "helper_theory", child["case"] + "_proof_lib") == default:
                return case + "_program_proof_lib"
    return default


def task_helper_theory(state: dict, task: dict) -> str:
    # A prepared task's identity cannot change when dependency files change.
    name = task.get("helper_theory", state["case"] + "_proof_lib")
    if name not in {state["case"] + suffix for suffix in
                    ("_proof_lib", "_strategy_proof_lib", "_program_proof_lib")}:
        raise ValueError("invalid task helper theory identity")
    return name


def current_helper_seed(context, group):
    payload = getattr(context, "files", {}).get(group["helper_theory"] + ".thy")
    return payload.decode("utf-8") if payload is not None else helper_seed(
        group["helper_theory"], Path(context.state["target_files"]["goal_file"]).stem)


def helper_additions(seed, text):
    existing = {item["name"] for item in source_parser().text_declarations(seed)}
    return [item for item in source_parser().text_declarations(text) if item["name"] not in existing]


def combine_helpers(seed, texts):
    """Append independently checked group declarations to one case theory."""
    additions, names = [], {item["name"] for item in source_parser().text_declarations(seed)}
    for text in texts:
        for item in helper_additions(seed, text):
            if item["name"] in names:
                raise ValueError("conflicting helper declaration: " + item["name"])
            names.add(item["name"])
            additions.append(text[item["start"]:item["end"]])
    end = [start for token, start, _ in source_parser().tokens(seed) if token == "end"][-1]
    return seed[:end] + "\n\n".join(additions) + "\n" + seed[end:]


def load_context(state: dict, task: dict, *, source_directory=None) -> IsabelleProvingContext:
    from controller_state import attempt_paths
    root, run = Path(state["main_root"]), Path(state["run_root"])
    target = state["target_files"]
    source = fixed_path_under(Path(source_directory) if source_directory is not None else
                              root / target["formal_directory"], root, label="case sources")
    review = state["attempts"].get(task.get("source_vc_checking"))
    plan_path = attempt_paths(state, review)["group_plan"] if review else Path(state["report_root"]) / "group_plan.json"
    index = manual_index(source / Path(target["proof_manual_file"]).name)
    groups = group_entries_from_plan(index, json.loads(plan_path.read_text(encoding="utf-8")))
    directory = fixed_path_under(run / task["attempt_id"], run, label="proving directory")
    reports = Path(state["report_root"]) / "rounds" / task["attempt_id"]
    files = {}
    for path in source.iterdir():
        if path.is_file() and (path.suffix in {".thy", ".tsv", ".json"} or path.name == "ROOT"):
            snapshot = _lexical_regular_file_snapshot(root=root, relative=path.relative_to(root).as_posix(), label="case proof input")
            if snapshot["state"] != "present":
                raise ValueError("case proof input is not a regular file")
            files[path.name] = snapshot["data"]
    for number, group in enumerate(groups):
        name = f"group_{number:02d}__{slug(group['id'])}"
        copied = directory / "groups" / name
        report = reports / "groups" / name
        helper = task_helper_theory(state, task)
        group.update(directory=str(copied), report_directory=str(report),
                     proof_manual=str(copied / Path(target["proof_manual_file"]).name),
                     group_worker_lib=str(copied / (helper + ".thy")), helper_theory=helper)
    lib_name = Path(target["formal_case_lib"]).name
    return IsabelleProvingContext(state, root, run, task["attempt_id"], directory, reports,
        Path(target["proof_manual_file"]), Path(target["formal_case_lib"]), groups, files,
        files[lib_name].decode("utf-8") if lib_name in files else None)


def seed_manual(context, group):
    return add_imports(proof_route_seed(context, selected_splits(group)), [group["helper_theory"]])


def selected_splits(group):
    return {s["name"] for w in group["witnesses"] if w.get("proof_mode", "LLM_pre_process") == "aggressive_pre_process"
            for s in w["split_goals"]}


def check_fresh_manual(fresh, proved, *, groups, helper, goal):
    """Compare generator declarations without comparing allowed proof bodies."""
    parser = source_parser()
    expected = {d["name"]: d for d in parser.text_declarations(fresh)}
    actual = {d["name"]: d for d in parser.text_declarations(proved)}
    if len(actual) != len(parser.text_declarations(proved)):
        raise ValueError("duplicate published manual declaration")
    optional = {"proof_of_" + s["name"] for group in groups
                for witness in group["witnesses"] for s in witness["split_goals"]}
    required = {"proof_of_" + name for group in groups for name in selected_splits(group)}
    missing = set(expected) - set(actual)
    if set(actual) - set(expected) or not missing <= optional - required:
        raise ValueError("fresh manual declaration coverage differs")
    fresh = parser.omit_unused_split_drafts(fresh, {name.removeprefix("proof_of_") for name in missing})
    proved = replace_helper_import(proved, helper, goal)

    def skeleton(text):
        for declaration in reversed(parser.text_declarations(text)):
            text = text[:declaration["body_start"]] + " __PROOF_BODY__ " + text[declaration["end"]:]
        return [token for token, _, _ in parser.tokens(text)]

    if skeleton(fresh) != skeleton(proved):
        raise ValueError("fresh manual statement, registration, order or context differs")


def assigned_proofs(group):
    return {w["name"] for w in group["witnesses"]} | selected_splits(group)


def proof_route_seed(context, required):
    """Select existing proof drafts, without creating proofs or rewriting goals.

    Only role=split entries in the generator manifest can be omitted. Required
    splits must already have declarations; absent drafts are an error, never
    recreated with a placeholder. Completed proofs are preserved unchanged.
    """
    text = context.files[context.proof_manual.name].decode("utf-8")
    metadata = context.files.get("ISABELLE_GOALS.tsv")
    splits = ({r[1] for line in metadata.decode("utf-8").splitlines()
               if (r := line.split("\t"))[0] == "goal" and r[2] == "split"}
              if metadata is not None else
              {s["name"] for g in context.groups for w in g["witnesses"] for s in w["split_goals"]})
    if not required <= splits:
        raise ValueError("proof route requests an unregistered split")
    present = {d["name"] for d in source_parser().text_declarations(text)}
    if {"proof_of_" + n for n in required} - present:
        raise ValueError("selected split proof draft is absent; no placeholder was created")
    return source_parser().omit_unused_split_drafts(text, splits - required)


def render_handoff(context, group, *, feedback=None):
    from controller_invocations import invocation
    report = Path(group["report_directory"])
    report.mkdir(parents=True, exist_ok=True)
    assignment = {"backend": "isabelle", "round": context.round_id, "group": group["id"],
                  "task_kind": context.state.get("task_kind", "program"),
                  "target_files": context.state["target_files"],
                  "directory": group["directory"], "manual": group["proof_manual"], "helper": group["group_worker_lib"],
                  "reference_case_hints": list(context.state.get("problem_context", {}).get("reference_case_hints", [])),
                  "witnesses": group["witnesses"], "helpers": group["helpers"], "feedback": feedback,
                  "report": str(report / "group_worker_report.json")}
    commands = [invocation(context.state, "check-proof", "--round", context.round_id, "--group", group["id"], "--target-kind", kind)
                for kind in ("group-development", "group-check")]
    text = ("# Isabelle proof group\n\nRead the group-worker-proving skill and its Isabelle backend instructions.\n\n"
            "Edit only assigned proof bodies in the copied manual and proved lemmas in the group helper. "
            "LLM_pre_process proves the complete primary obligation using its original branch; unused split drafts are omitted by the controller and export no facts. "
            "aggressive_pre_process must prove every listed split and assemble the primary obligation from the strategy-processed branch. "
            "These source-aligned names select proof routes, not Rocq tactics executable in Isabelle. "
            "Keep statements, contexts, instances and theorem registration unchanged. Other groups' facts are removed from the acceptance build. "
            "Read the supplied reference_case_hints first when locating compatible old proofs. Match current propositions, types, premises and instances, then preserve the mathematical proof and make only necessary interface/binder adaptations. "
            "Reference hints are read-only guidance, not accepted proofs or additional assumptions. Check fact names from source before a consolidated check; do not repeatedly build to guess names or rediscover an existing proof. "
            "For mechanically adapted compatible proofs, worker prechecks are optional; main acceptance still runs the full current-group check. Never report an unexecuted precheck as passed. "
            "Fix quantified variables and premises before instantiating split facts; avoid whole-formula auto/blast over universal split theorems. "
            "Check exact definition owners and available notation in this proof context; interpretation does not install every locale-local notation. "
            "Format 6 witnesses are abbreviations: their statements already expand, and no witness_def theorem exists. "
            "Do not guess schematic variable names or their order after rule_format; inspect the theorem or use spec in its actual quantifier order. "
            "For a diagnostic check, insert print_state only in the permitted proof copy and use the supplied debug/development command. "
            "When a checkpoint is reached, the templates check report links read-only kernel snapshots and the native syntax log; missing checkpoints are not proof evidence. "
            "Do not edit the case library, C input, generated goals, auto proofs or manifests. "
            "Helpers must have the assigned ownership suffix. Write the terminal report last and stop writing before acceptance.\n\n"
            "```json\n" + json.dumps(assignment, indent=2) + "\n```\n\n```json\n" + json.dumps(commands, indent=2) + "\n```\n")
    atomic_write_text(report / "group_worker_input.md", text)


def prepare(context):
    for group in context.groups:
        directory = Path(group["directory"])
        directory.mkdir(parents=True, exist_ok=False)
        for name, payload in context.files.items():
            atomic_write_bytes(directory / name, payload)
        atomic_write_text(Path(group["group_worker_lib"]), current_helper_seed(context, group))
        atomic_write_text(Path(group["proof_manual"]), seed_manual(context, group))
        render_handoff(context, group)
        atomic_write_text(Path(group["report_directory"]) / "group_worker_report.json", '{"status":"pending"}\n')
    return context.groups


def helper_errors(context, group, text, *, complete):
    parser = source_parser()
    expected = current_helper_seed(context, group)
    declarations = helper_additions(expected, text)
    stripped = text
    for item in reversed(declarations):
        stripped = stripped[:item["start"]] + stripped[item["end"]:]
    errors = []
    if [t[0] for t in parser.tokens(stripped)] != [t[0] for t in parser.tokens(expected)]:
        errors.append("group helper may add only proved lemmas, not definitions, imports or semantic assumptions")
    suffix = group["helper_namespace"]["suffix"]
    if any(not item["name"].endswith(suffix) for item in declarations):
        errors.append("group helper has a declaration without its owner suffix")
    if complete:
        errors.extend(proof_safety_errors(text))
    return errors


def validate(context, group_id, *, complete=True):
    group = next((g for g in context.groups if g["id"] == group_id), None)
    if group is None:
        return {"errors": ["unknown group"], "recoverable": False, "group": None}
    errors = []
    try:
        directory = fixed_path_under(Path(group["directory"]), context.run_root, label="group directory")
        expected_names = set(context.files) | {Path(group["group_worker_lib"]).name}
        if {p.name for p in directory.iterdir()} != expected_names:
            errors.append("group contains missing or unexpected files")
        for name, original in context.files.items():
            if name in {context.proof_manual.name, Path(group["group_worker_lib"]).name}:
                continue
            snapshot = _lexical_regular_file_snapshot(root=context.main_root, relative=(directory / name).relative_to(context.main_root).as_posix(), label="read-only group input")
            if snapshot.get("data") != original:
                errors.append("read-only group input changed: " + name)
        for role in ("proof_manual", "group_worker_lib"):
            path = fixed_path_under(Path(group[role]), directory, label="group proof source")
            snapshot = _lexical_regular_file_snapshot(root=context.main_root, relative=path.relative_to(context.main_root).as_posix(), label="group proof source")
            if snapshot.get("state") != "present":
                errors.append("group proof source is not a regular file: " + role)
        with tempfile.TemporaryDirectory(prefix="proof-boundary-", dir=context.report_directory) as temporary:
            seed = Path(temporary) / context.proof_manual.name
            atomic_write_text(seed, seed_manual(context, group))
            assigned = assigned_proofs(group)
            errors.extend(edit_errors(seed, Path(group["proof_manual"]), assigned, complete=complete))
        helper = Path(group["group_worker_lib"]).read_text(encoding="utf-8")
        errors.extend(helper_errors(context, group, helper, complete=complete))
    except (ValueError, OSError) as exc:
        errors.append(str(exc))
    return {"errors": errors, "group": group, "recoverable": bool(errors)}


def merge(context):
    failures, replacements, helpers, helper_texts = {}, {}, {}, []
    removed_helpers = []
    for group in context.groups:
        checked = validate(context, group["id"])
        report = Path(group["report_directory"]) / "group_worker_report.json"
        if not report.is_file() or json.loads(report.read_text(encoding="utf-8")) != {"status": "completed"}:
            checked["errors"].append("group report is not completed")
        if checked["errors"]:
            failures[group["id"]] = checked["errors"]
            continue
        text = Path(group["proof_manual"]).read_text(encoding="utf-8")
        names = {"proof_of_" + name for name in assigned_proofs(group)}
        for item in source_parser().text_declarations(text):
            if item["name"] in names:
                replacements[item["name"]] = text[item["body_start"]:item["end"]]
        helper_texts.append(Path(group["group_worker_lib"]).read_text(encoding="utf-8"))
    if failures:
        return {"status": "failed", "group_errors": failures}
    required = set().union(*(selected_splits(g) for g in context.groups)) if context.groups else set()
    text = proof_route_seed(context, required)
    for item in reversed(source_parser().text_declarations(text)):
        if item["name"] in replacements:
            text = text[:item["body_start"]] + replacements[item["name"]] + text[item["end"]:]
    if context.groups or context.state.get("case"):
        group = context.groups[0] if context.groups else {
            "helper_theory": task_helper_theory(context.state,
                context.state.get("attempts", {}).get(context.round_id, {}))}
        helper_name = group["helper_theory"] + ".thy"
        seed = current_helper_seed(context, group)
        try:
            if any(helper_additions(seed, helper) for helper in helper_texts):
                helpers[helper_name] = combine_helpers(seed, helper_texts).encode("utf-8")
            elif helper_name in context.files:
                goal = Path(context.state["target_files"]["goal_file"]).stem
                if empty_helper(seed, group["helper_theory"], goal):
                    for name, payload in context.files.items():
                        if name in {helper_name, context.proof_manual.name} or not (name.endswith(".thy") or name == "ROOT"):
                            continue
                        if any(token.strip('"').removesuffix('.thy') == group["helper_theory"]
                               for token, _, _ in source_parser().tokens(payload.decode("utf-8"))):
                            raise ValueError("empty helper is referenced by a read-only input: " + name)
                    text = replace_helper_import(text, group["helper_theory"], goal)
                    removed_helpers.append(helper_name)
                else:
                    helpers[helper_name] = context.files[helper_name]
        except ValueError as exc:
            return {"status": "failed", "errors": [str(exc)]}
        if helper_name in helpers:
            text = add_imports(text, [group["helper_theory"]])
    output = context.directory / "proving_merged"
    output.mkdir(parents=True, exist_ok=True)
    payloads = {**{n: p for n, p in context.files.items() if n not in removed_helpers},
                **helpers, context.proof_manual.name: text.encode("utf-8")}
    unexpected = {path.name for path in output.iterdir()} - payloads.keys()
    if unexpected:
        return {"status": "failed", "errors": ["unexpected files in merged candidate: " + ", ".join(sorted(unexpected))]}
    for name, payload in payloads.items():
        atomic_write_bytes(output / name, payload)
    return {"status": "passed", "candidate": {"proof_manual": str(output / context.proof_manual.name),
            "formal_case_lib": str(output / context.formal_case_lib.name) if context.library is not None else None,
            "helpers": list(helpers), "removed_helpers": removed_helpers}, "directory": str(output)}
