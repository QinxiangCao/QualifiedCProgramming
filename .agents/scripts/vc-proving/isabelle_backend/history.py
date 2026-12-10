"""Backend-specific, byte-bound annotation history and failed-VC lookup."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

from atomic_file import atomic_write_bytes
from file_integrity import _lexical_regular_file_snapshot
from path_utils import fixed_path_under
from isabelle_backend.tooling import manual_index, source_parser

HISTORY_RECORD = "ISABELLE_HISTORY.json"
GENERATED = ("goal_file", "proof_auto_file", "proof_manual_file", "goal_check_file")
METADATA = ("ROOT", "ISABELLE_FILES.tsv", "ISABELLE_GOALS.tsv", "GENERATION_TOOL.json")


def _sha(payload):
    return hashlib.sha256(payload).hexdigest()


def _read(root, relative, *, optional=False):
    snapshot = _lexical_regular_file_snapshot(root=Path(root), relative=str(relative), label="Isabelle history input")
    if optional and snapshot["state"] == "missing":
        return None
    if snapshot["state"] != "present":
        raise ValueError("missing or unsafe Isabelle history input: " + str(relative))
    return snapshot["data"]


def history_targets(state):
    target = state["target_files"]
    paths = [target[key] for key in ("c_file", "formal_case_lib", *GENERATED)]
    paths += [(Path(target["formal_directory"]) / name).as_posix() for name in METADATA]
    from isabelle_backend.tooling import annotation_paths
    paths.extend(path.relative_to(Path(state["main_root"])).as_posix() for path in annotation_paths(state))
    support = (Path(target["formal_directory"]) / "LIBRARY_SUPPORT_INPUTS.json").as_posix()
    paths.append(support)
    from isabelle_backend.generation import program_support_files
    staged = set(program_support_files(state, local_only=True))
    for source in program_support_files(state):
        paths.append(source.relative_to(Path(state["main_root"])).as_posix())
        if source in staged:
            paths.append((Path(target["formal_directory"]) / source.name).as_posix())
    return list(dict.fromkeys(paths))


def _identity(state, attempt, stage):
    if state.get("backend") != "isabelle":
        raise ValueError("Isabelle history cannot be used for another backend")
    return dict(version=1, backend="isabelle", run_id=state["run_id"],
                attempt_id=attempt["attempt_id"], stage=stage)


def _rows(payload):
    rows = [line.split("\t") for line in payload.decode("utf-8").splitlines() if line]
    if ['interface_version','6'] not in rows or ['input_mode','source-annotations'] not in rows:
        raise ValueError("historical package requires abbreviation format 6; use the original controller for older history")
    goals = [row[1] for row in rows if row[0] == "goal" and len(row) == 3]
    if len(goals) != len(set(goals)):
        raise ValueError("historical goal manifest has duplicate identities")
    if any(row[0] == "goal" and (len(row) != 3 or row[2] not in
           {"primary-auto", "primary-manual", "split", "auxiliary", "strategy", "aux"}) for row in rows):
        raise ValueError("invalid historical goal role")
    if any(row[0] == "type_parameter" and len(row) != 5 for row in rows):
        raise ValueError("invalid historical type parameter")
    parameters = [row for row in rows if row[0] == "type_parameter"]
    if any(row[1] not in goals for row in parameters) or len({(row[1], row[2]) for row in parameters}) != len(parameters):
        raise ValueError("historical type parameter has no unique goal binding")
    return rows


def _validate_bundle(state, payloads, *, required):
    if not required:
        return
    target = state["target_files"]
    formal = Path(target["formal_directory"])
    manifest = payloads.get((formal / "ISABELLE_GOALS.tsv").as_posix())
    if manifest is None:
        if required:
            raise ValueError("accepted Isabelle history requires its generated goal manifest")
        return
    rows = _rows(manifest)
    meta = {row[0]: row[1] for row in rows if len(row) == 2}
    for key, relative in (("input_sha256", target["c_file"]),):
        data = payloads.get(relative)
        if data is not None and meta.get(key) != _sha(data):
            raise ValueError("history manifest input mismatch: " + relative)
    root = Path(state["main_root"])
    for row in rows:
        if row[0] != "input_dependency": continue
        path = Path(row[1])
        try: relative = path.relative_to(root).as_posix()
        except ValueError: raise ValueError("historical source dependency lies outside repository")
        if payloads.get(relative) is None or _sha(payloads[relative]) != row[2]:
            raise ValueError("historical source dependency missing or changed: " + relative)
    if required:
        for relative in [target[key] for key in GENERATED] + [
                (formal / name).as_posix() for name in METADATA]:
            if payloads.get(relative) is None:
                raise ValueError("incomplete accepted history: " + relative)
        files = payloads[(formal / "ISABELLE_FILES.tsv").as_posix()].decode("utf-8")
        entries = [line.split("\t") for line in files.splitlines() if line]
        if any(len(entry) != 2 for entry in entries) or len({e[0] for e in entries}) != len(entries):
            raise ValueError("invalid historical generated-file hashes")
        if not {Path(target[role]).name for role in GENERATED} <= {entry[0] for entry in entries}:
            raise ValueError("historical generated-file hashes omit a theory")
        by_name = {Path(path).name: data for path, data in payloads.items() if data is not None}
        for name, digest in entries:
            if name not in by_name or _sha(by_name[name]) != digest:
                raise ValueError("historical generated-file hash mismatch: " + name)


def _put_missing(root, relative, payload):
    destination = fixed_path_under(Path(root) / relative, Path(root), label="history output")
    existing = _read(root, relative, optional=True)
    if existing is not None:
        if existing != payload:
            raise ValueError("history publication conflicts with existing bytes: " + str(relative))
        return
    def confirm():
        if _read(root, relative, optional=True) is not None:
            raise ValueError("history output changed during publication: " + str(relative))
    atomic_write_bytes(destination, payload, validate_commit=confirm)


def archive_annotation(state, attempt, stage, destination):
    """Commit a complete snapshot last; interrupted equal-byte copies can resume."""
    if stage not in {"before", "after"}:
        raise ValueError("unknown history stage")
    root = Path(state["main_root"])
    payloads = {path: _read(root, path, optional=True) for path in history_targets(state)}
    _validate_bundle(state, payloads, required=stage == "after")
    record = {**_identity(state, attempt, stage),
              "files": {path: _sha(data) if data is not None else None for path, data in payloads.items()}}
    encoded = (json.dumps(record, indent=2, sort_keys=True) + "\n").encode()
    # Check every existing leaf before publishing any new leaf.
    for path, data in {**payloads, HISTORY_RECORD: encoded}.items():
        current = _read(destination, path, optional=True)
        if current is not None and current != data:
            raise ValueError("existing history differs: " + path)
    for path, data in payloads.items():
        if data is not None:
            _put_missing(destination, path, data)
    if any(_read(root, path, optional=True) != data for path, data in payloads.items()):
        raise ValueError("annotation input changed while archiving history")
    _put_missing(destination, HISTORY_RECORD, encoded)


def _validated_record(state, attempt, destination):
    data = _read(destination, HISTORY_RECORD, optional=True)
    if data is None:
        return None
    record = json.loads(data)
    identity = _identity(state, attempt, "after")
    if any(record.get(key) != value for key, value in identity.items()) or not isinstance(record.get("files"), dict):
        raise ValueError("historical snapshot identity mismatch")
    if set(record["files"]) != set(history_targets(state)):
        raise ValueError("historical snapshot file inventory mismatch")
    for relative, digest in record["files"].items():
        payload = _read(destination, relative, optional=True)
        if (None if payload is None else _sha(payload)) != digest:
            raise ValueError("historical snapshot was changed: " + relative)
    return record


def _legacy_rows(state, annotation, destination):
    """Restore only a manifest explicitly pinned by the old successful receipt."""
    from controller_state import attempt_paths
    receipt_path = attempt_paths(state, annotation)["directory"] / "generated-goals-check.json"
    receipt_bytes = _read(Path(state["report_root"]), receipt_path.relative_to(state["report_root"]))
    receipt = json.loads(receipt_bytes)
    if (receipt.get("mode") != "goals" or receipt.get("status") != "goals-typechecked"
            or receipt.get("returncode") != 0):
        raise ValueError("history recovery needs its successful goal-check receipt")
    hashes = receipt.get("input_sha256", {})
    root, target = Path(state["main_root"]), state["target_files"]
    formal = Path(target["formal_directory"])
    relative = (formal / "ISABELLE_GOALS.tsv").as_posix()
    saved = _read(destination, relative, optional=True)
    manifest = saved if saved is not None else _read(root, relative)
    if not hashes.get("ISABELLE_GOALS.tsv") or _sha(manifest) != hashes["ISABELLE_GOALS.tsv"]:
        raise ValueError("historical goal manifest cannot be recovered from verified bytes")
    bound = {}
    for role in GENERATED:
        path = target[role]
        data = _read(destination, path)
        if not hashes.get(Path(path).name) or _sha(data) != hashes[Path(path).name]:
            raise ValueError("historical theory differs from receipt: " + path)
        if saved is None and _read(root, path) != data:
            raise ValueError("current theory cannot supply historical manifest identity: " + path)
        bound[path] = _sha(data)
    rows = _rows(manifest)
    meta = {row[0]: row[1] for row in rows if len(row) == 2}
    c_source = _read(destination, target["c_file"])
    if meta.get("input_sha256") != _sha(c_source):
        raise ValueError("historical C differs from the bound goal manifest")
    library = _read(destination, target["formal_case_lib"], optional=True)
    if library is not None:
        expected_library = hashes.get(Path(target["formal_case_lib"]).name)
        if not expected_library or _sha(library) != expected_library:
            raise ValueError("historical library differs from receipt")
    provenance = {**_identity(state, annotation, "after"), "receipt": str(receipt_path),
                  "receipt_sha256": _sha(receipt_bytes), "manifest_sha256": _sha(manifest), "files": bound}
    marker = (json.dumps(provenance, indent=2, sort_keys=True) + "\n").encode()
    # A crash between these two writes is safe to replay using the same receipt.
    _put_missing(destination, relative, manifest)
    _put_missing(destination, "ISABELLE_HISTORY_RECOVERY.json", marker)
    return rows


def _source_history(state, previous):
    from controller_state import attempt_paths
    task = state["attempts"][previous]
    annotation_id = previous if task["phase"] == "annotation" else task.get("source_annotation")
    annotation = state["attempts"].get(annotation_id)
    if not annotation:
        raise ValueError("failed VC has no source annotation history")
    destination = attempt_paths(state, annotation)["after"]
    record = _validated_record(state, annotation, destination)
    if record is None:
        rows = _legacy_rows(state, annotation, destination)
    else:
        relative = (Path(state["target_files"]["formal_directory"]) / "ISABELLE_GOALS.tsv").as_posix()
        if relative not in record["files"]:
            raise ValueError("history record does not bind the generated goal manifest")
        rows = _rows(_read(destination, relative))
    return task, destination, rows


def historical_proving_context(state, task):
    """Resolve original group assignments without consulting current case files."""
    from isabelle_backend.proving import load_context
    _, destination, _ = _source_history(state, task["attempt_id"])
    return load_context(state, task, source_directory=destination / state["target_files"]["formal_directory"])


def historical_manual_index(state, previous, manual):
    task, destination, rows = _source_history(state, previous)
    original = destination / state["target_files"]["proof_manual_file"]
    baseline = manual_index(original, rows=rows)
    index = manual_index(manual, rows=rows)
    for name, declaration in index["by_name"].items():
        source = baseline["by_name"].get(name)
        if source is None or (declaration.get("declaration_present", True) and
                              source["statement_sha256"] != declaration["statement_sha256"]):
            raise ValueError("failed VC statement differs from historical generation: " + name)
    if Path(manual) != original:
        # Group helpers may add exactly the controller-selected helper import.
        from isabelle_backend.proving import add_imports
        expected = original.read_text(encoding="utf-8")
        helper = task.get("helper_theory")
        if helper:
            expected = add_imports(expected, [helper])
        actual = Path(manual).read_text(encoding="utf-8")
        parser = source_parser()
        present = {item["name"] for item in parser.text_declarations(actual)}
        omitted = {name for name, item in index["by_name"].items()
                   if item["parent"] is not None and "proof_of_" + name not in present}
        expected = parser.omit_unused_split_drafts(expected, omitted)
        def skeleton(text):
            for item in reversed(parser.text_declarations(text)):
                text = text[:item["body_start"]] + ' __PROOF_BODY__ ' + text[item["end"]:]
            return [token[0] for token in parser.tokens(text)]
        if skeleton(expected) != skeleton(actual):
            raise ValueError("group proof context differs from source annotation history")
        for role in ("goal_file", "proof_auto_file"):
            copied = Path(manual).parent / Path(state["target_files"][role]).name
            if _read(copied.parent, copied.name) != _read(destination, state["target_files"][role]):
                raise ValueError("group proof inputs differ from annotation history")
    return index
