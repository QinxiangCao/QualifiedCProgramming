"""Isolate a collection refresh; report changes without replacing existing proofs.

Publication is deliberately separate from generation. Shared output variants or
failed jobs must be inspected before applying any candidate to the source tree.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

from generation_tasks import (ROOT, SOURCES, command,
                              discover_vcs, outputs, task_name)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest() if path.is_file() else None


def publication_items(results):
    destinations = {}
    for result in results:
        if result["exit_code"]:
            raise ValueError("Failed generation must be reviewed before publication")
        for item in result["files"]:
            if not item["manual"]:
                destinations.setdefault(item["destination"], []).append((result, item))
    selected = []
    for destination, variants in sorted(destinations.items()):
        item = variants[0][1]
        if len({v[1]["after"] for v in variants}) > 1:
            # A same-stem standalone strategy sees only its included headers,
            # not the C-local types or function Specs. Both consumers use the
            # translation unit's Program and Spec. This rule never selects
            # among different C owners or resolves canonical header conflicts.
            owners = [v for v in variants
                      if Path(v[0]["source"]).suffix == ".c"
                      and Path(destination).name in (
                          Path(v[0]["source"]).stem + "_c_program.v",
                          Path(v[0]["source"]).stem + "_c_program_spec.v")]
            if len(owners) != 1 or any(Path(v[0]["source"]).suffix not in (".c", ".strategies")
                                       or Path(v[0]["source"]).with_suffix(".c") != Path(owners[0][0]["source"])
                                       for v in variants):
                raise ValueError(f"Unresolved shared output variants: {destination}")
            item = owners[0][1]
        selected.append(item)
    return selected


def publish(audit):
    results = json.loads((audit / "cases.json").read_text(encoding="utf-8"))
    items = publication_items(results)
    # Validate the whole set before writing, including external edits since
    # generation. Never replace manuals, libraries, or arbitrary directories.
    for item in items:
        destination = (ROOT / item["destination"]).resolve()
        if not destination.is_relative_to(ROOT / "Rocq") or destination.suffix != ".v":
            raise ValueError(f"Invalid generated destination: {destination}")
        if digest(destination) != item["before"] or digest(Path(item["candidate"])) != item["after"]:
            raise ValueError(f"Input changed after generation: {destination}")
    backup = audit / "publication-backup"
    backup.mkdir(exist_ok=False)
    changed = [item for item in items if item["before"] != item["after"]]
    for item in changed:
        destination = ROOT / item["destination"]
        if destination.is_file():
            saved = backup / item["destination"]
            saved.parent.mkdir(parents=True, exist_ok=True)
            saved.write_bytes(destination.read_bytes())
    (audit / "publication.json").write_text(json.dumps(changed, indent=2), encoding="utf-8")
    for item in changed:
        destination = ROOT / item["destination"]
        destination.parent.mkdir(parents=True, exist_ok=True)
        staging = destination.with_name(destination.name + ".refresh.tmp")
        with staging.open("xb") as stream:
            stream.write(Path(item["candidate"]).read_bytes())
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(staging, destination)
    print(f"Published {len(changed)} generated files; existing proofs preserved; backup: {backup}")


def generate_one(task, directory):
    directory.mkdir(parents=True, exist_ok=False)
    args, _ = command(task, output=directory, manual_templates=True)
    started = time.monotonic()
    with (directory / "stdout.log").open("wb") as stdout, (directory / "stderr.log").open("wb") as stderr:
        result = subprocess.run(args, cwd=ROOT, stdin=subprocess.DEVNULL,
                                stdout=stdout, stderr=stderr, check=False)
    files = []
    if result.returncode == 0:
        for item in outputs(task):
            candidate = directory / item.candidate
            if not candidate.is_file():
                if not item.optional:
                    raise RuntimeError(f"Missing required output: {candidate}")
                continue
            destination = ROOT / item.source
            files.append({"destination": item.source.as_posix(),
                          "candidate": str(candidate), "manual": item.manual,
                          "before": digest(destination), "after": digest(candidate)})
    return {"source": task_name(task), "exit_code": result.returncode,
            "seconds": round(time.monotonic() - started, 3),
            "command": args, "directory": str(directory), "files": files}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--collection")
    parser.add_argument("--audit-root", required=True, type=Path)
    parser.add_argument("--publish", action="store_true")
    parser.add_argument("-j", "--jobs", type=int, default=2, choices=range(1, 5))
    options = parser.parse_args()
    if options.publish:
        publish(options.audit_root.resolve())
        return 0
    if not options.collection:
        parser.error("--collection is required for generation")
    collection = Path(options.collection)
    if collection.is_absolute() or ".." in collection.parts:
        parser.error("collection must be a relative QCP_examples directory")
    audit = options.audit_root.resolve()
    audit.mkdir(parents=True, exist_ok=False)
    tasks = [task for task in discover_vcs()
             if SOURCES / collection in task.source.parents]
    if not tasks:
        parser.error("no tasks in collection")
    results = []
    with ThreadPoolExecutor(max_workers=options.jobs) as workers:
        pending = {workers.submit(generate_one, task, audit / f"case-{index:04}"): task
                   for index, task in enumerate(tasks, 1)}
        for future in as_completed(pending):
            result = future.result()
            results.append(result)
            print(f"[{result['exit_code']}] {result['source']} ({result['seconds']}s)", flush=True)
            (audit / "cases.json").write_text(json.dumps(results, indent=2), encoding="utf-8")
    destinations = {}
    for result in results:
        for item in result["files"]:
            destinations.setdefault(item["destination"], []).append(item)
    summary = {"tasks": len(tasks), "success": sum(r["exit_code"] == 0 for r in results),
               "failed": [r["source"] for r in results if r["exit_code"]],
               "changed": [], "new": [], "preserved_manual": [], "shared_variants": []}
    for destination, variants in sorted(destinations.items()):
        item = variants[0]
        if item["manual"]:
            summary["preserved_manual"].append(destination)
            continue
        if len({v["after"] for v in variants}) > 1:
            summary["shared_variants"].append(destination)
        if item["before"] is None:
            summary["new"].append(destination)
        elif any(v["before"] != v["after"] for v in variants):
            summary["changed"].append(destination)
    (audit / "summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(json.dumps({k: len(v) if isinstance(v, list) else v for k, v in summary.items()}))
    return bool(summary["failed"])


if __name__ == "__main__":
    raise SystemExit(main())
