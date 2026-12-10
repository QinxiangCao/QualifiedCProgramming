#!/usr/bin/env python3
"""Extract and compare user-provided specification freezes.

The annotation agent owns the whole C file and the case lib, but a run may fix
part of that surface as an input rather than something to redesign.  This module
extracts exactly that surface so the controller can compare it before and after
an annotation attempt.

Baseline entries must survive token-identical. Rocq declarations and imports
are separate entries, so new entries may be added without editing old ones.
Isabelle retains an ordered theory prefix to protect contexts and name binding;
only a body-free theory seed may extend its imports while retaining every old
import in order. A nonempty Isabelle library keeps the exact prefix rule.

The user hard-input freeze extracts the following surface (frozen when
``--freeze-spec`` names the owning function, or always for the shared surface):

``extern_coq``    one entry per ``(name : type)`` inside ``/*@ Extern Coq ... */``
``import_coq``    one entry per module in ``/*@ Import Coq Require Import ... */``
``specs``         one entry per function spec block, keyed ``<function>::<spec>``;
                  covers named specs and the ``<= other_spec`` refinement clause
``lib``           Rocq declaration/import entries, or an Isabelle theory prefix

"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path
from typing import Any

SCRIPT_DIR = Path(__file__).resolve().parent
# `proof_manual_utils` is the shared Coq-source implementation and lives beside
# the vc-proving scripts.  controller.py already puts that directory on the path;
# repeat it here so this module also works as a standalone command.
VC_PROVING_SCRIPTS = SCRIPT_DIR.parent / "vc-proving"
for _path in (SCRIPT_DIR, VC_PROVING_SCRIPTS):
    if str(_path) not in sys.path:
        sys.path.insert(0, str(_path))

from proof_manual_utils import _coq_commands, coq_token_text, parse_lib_declarations

ANNOTATION_RE = re.compile(r"/\*@(.*?)\*/", re.DOTALL)
EXTERN_ENTRY_RE = re.compile(
    r"\(\s*([A-Za-z_][A-Za-z0-9_:']*)\s*:(.*?)\)\s*(?=\(|$)", re.DOTALL
)
IMPORT_RE = re.compile(r"Import\s+Coq\s+Require\s+Import\s+(.+)", re.DOTALL)
SPEC_HEAD_RE = re.compile(
    r"^\s*(?:(?P<name>[A-Za-z_][A-Za-z0-9_']*)\s*(?P<refines><=\s*[A-Za-z_][A-Za-z0-9_']*)?\s*)?"
    r"(?=With\b|Require\b)",
    re.DOTALL,
)
BODY_ONLY_KEYWORDS = ("Inv", "Assert", "Given", "where", "Branch")
# `int *foo(...)`, `static long long solver(...)`, `int * constr(char *patn)`
DECLARATOR_RE = re.compile(
    r"([A-Za-z_][A-Za-z0-9_]*)\s*\([^;{]*$", re.DOTALL
)


def normalize(text: str) -> str:
    """Collapse formatting so only tokens remain significant."""

    return " ".join(text.split())


def _strip_comments(text: str) -> str:
    """Drop every comment: annotations first, then ordinary C comments.

    Ordinary comments matter because prose routinely contains text that looks
    like a declarator -- a file header reading ``Codeforces 32/A - Reconnaissance
    (rating 800)`` otherwise wins over the real signature below it.
    """

    text = ANNOTATION_RE.sub(" ", text)
    text = re.sub(r"/\*.*?\*/", " ", text, flags=re.DOTALL)
    return re.sub(r"//[^\n]*", "", text)


def _enclosing_function(source: str, comment_start: int) -> str:
    """Return the function whose signature precedes this annotation block."""

    head = _strip_comments(source[:comment_start])
    # Parenthesized macro values are not C function declarators.  In particular,
    # a leading `#define INF (1LL << 62)` must not own the first function's spec.
    head = re.sub(r"(?m)^[ \t]*#(?:[^\n]*\\\r?\n)*[^\n]*", "", head)
    head = head[head.rfind(";") + 1 :]
    head = head[head.rfind("}") + 1 :]
    match = DECLARATOR_RE.search(head)
    return match.group(1) if match else "<unknown>"


def extract_c(source: str) -> dict[str, Any]:
    extern: dict[str, str] = {}
    imports: dict[str, str] = {}
    specs: dict[str, str] = {}

    for match in ANNOTATION_RE.finditer(source):
        body = match.group(1)
        stripped = body.strip()

        if stripped.startswith("Extern Coq"):
            for entry in EXTERN_ENTRY_RE.finditer(stripped[len("Extern Coq") :]):
                extern[normalize(entry.group(1))] = normalize(entry.group(2))
            continue

        importing = IMPORT_RE.search(stripped)
        if importing:
            for module in importing.group(1).replace(",", " ").split():
                imports[normalize(module)] = normalize(module)
            continue

        if stripped.startswith(BODY_ONLY_KEYWORDS):
            continue
        if "Require" not in stripped and "Ensure" not in stripped:
            continue

        head = SPEC_HEAD_RE.match(stripped)
        spec_name = (head.group("name") if head else None) or "<default>"
        function = _enclosing_function(source, match.start())
        specs[f"{function}::{spec_name}"] = normalize(stripped)

    return {"extern_coq": extern, "import_coq": imports, "specs": specs}


def extract_lib(text: str, *, backend: str = "rocq") -> dict[str, Any]:
    """Freeze every import block by its tokens, retaining a readable command.

    Imports sharing a final module and repeated commands with different trailing
    scope settings remain distinct. Identical copies remain harmless.
    """

    if backend == "isabelle":
        from isabelle_backend.tooling import library_surface
        return library_surface(text)
    declarations: dict[str, str] = {}
    imports: dict[str, str] = {}
    for declaration in parse_lib_declarations(text):
        name = str(declaration["name"])
        tokens = coq_token_text(str(declaration["block"]))
        if str(declaration.get("kind")) == "Import":
            command = _coq_commands(str(declaration["block"]))[0][0]
            imports[tokens] = " ".join(coq_token_text(command).splitlines())
        else:
            declarations[name] = tokens
    return {
        "declarations": declarations,
        "imports": imports,
    }


def extract_spec_surface(
    c_file: Path, lib_file: Path | None
) -> dict[str, Any]:
    """Controller entry point: extract the surface a frozen run must preserve."""

    return extract(c_file, lib_file)


def spec_freeze_findings(
    record: dict[str, Any] | None,
    *,
    c_file: Path,
    lib_file: Path | None,
) -> list[dict[str, str]]:
    """Controller entry point: compare the current surface with the baseline.

    ``record`` is ``state["spec_freeze"]``; ``None`` means the run did not freeze
    anything, so there is nothing to compare.
    """

    if not record or record.get("baseline") is None:
        return []
    findings = compare(
        record["baseline"],
        extract(c_file, lib_file),
        list(record.get("functions") or []) or None,
    )
    for filename, baseline in record.get("isabelle_annotations", {}).items():
        path = Path(filename)
        current = isabelle_annotation_entries(path) if path.is_file() else {}
        for key, expected in baseline.items():
            same = current.get(key) == expected
            if key == '@commands' and key in current:
                old_order, new_order = json.loads(expected), json.loads(current[key])
                same = new_order[:len(old_order)] == old_order
            if not same:
                findings.append({"section":"isabelle_annotations","entry":filename+":"+key,"kind":"changed-or-removed"})
    return findings


def isabelle_annotation_entries(path):
    # Quoted C text and ordinary comments cannot introduce an annotation.
    pattern = re.compile(r'"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|/\*@(?P<block>.*?)\*/|//@(?P<line>[^\n]*)|/\*.*?\*/|//[^\n]*', re.S)
    entries = {}
    commands = []
    for match in pattern.finditer(Path(path).read_text(encoding="utf-8")):
        body = match.group('block') if match.group('block') is not None else match.group('line')
        if body is None: continue
        body = normalize(body)
        if body.startswith('Printing Isabelle Name '):
            name, sep, target = body[len('Printing Isabelle Name '):].partition(':=')
            if not sep: raise ValueError('invalid Isabelle name annotation')
            key, value = 'name:'+name.strip(), target.strip()
        elif body.startswith(('Import Isabelle ', 'Extern Coq ', 'include strategies ')):
            key, value = body, body
            if body.startswith('Import Isabelle '): commands.append(body)
        else: continue
        if key in entries and entries[key] != value: raise ValueError('conflicting Isabelle annotation: '+key)
        entries[key] = value
    if commands: entries['@commands'] = json.dumps(commands,ensure_ascii=True)
    return entries


def extract(
    c_file: Path, lib_file: Path | None
) -> dict[str, Any]:
    surface = extract_c(c_file.read_text(encoding="utf-8"))
    surface["lib"] = (
        extract_lib(
            lib_file.read_text(encoding="utf-8"),
            backend="isabelle" if lib_file.suffix == ".thy" else "rocq",
        )
        if lib_file is not None and lib_file.is_file()
        else {}
    )
    return surface


def compare(
    baseline: dict[str, Any],
    current: dict[str, Any],
    frozen_functions: list[str] | None,
) -> list[dict[str, str]]:
    """Report baseline entries that were removed or altered.

    ``frozen_functions`` restricts the ``specs`` section; ``None`` freezes every
    function.  The shared surface -- ``extern_coq``, ``import_coq`` and ``lib`` --
    is always compared, because a frozen spec's meaning depends on it.
    """

    findings: list[dict[str, str]] = []
    baseline_lib = baseline.get("lib", {})
    sections = {
        "extern_coq": baseline.get("extern_coq", {}),
        "import_coq": baseline.get("import_coq", {}),
        "specs": baseline.get("specs", {}),
        "lib.declarations": baseline.get("lib", {}).get("declarations", {}),
        "lib.imports": baseline_lib.get("imports", {}),
    }
    for section, entries in sections.items():
        for key, before in entries.items():
            if (
                section == "specs"
                and frozen_functions is not None
                and key.split("::", 1)[0] not in frozen_functions
            ):
                continue
            scope: Any = current
            for part in section.split("."):
                scope = scope.get(part, {}) if isinstance(scope, dict) else {}
            after = scope.get(key) if isinstance(scope, dict) else None
            entry = before if section == "lib.imports" else key
            if after is None:
                findings.append(
                    {"section": section, "entry": entry, "kind": "removed"}
                )
            elif (section == "lib.declarations" and key == "theory_prefix"
                  and isinstance(after, str)):
                from isabelle_backend.tooling import library_prefix_preserved
                if library_prefix_preserved(before, after):
                    continue
                if after != before:
                    findings.append({"section": section, "entry": entry, "kind": "changed",
                                     "baseline": before, "current": after})
            elif after != before:
                findings.append(
                    {
                        "section": section,
                        "entry": entry,
                        "kind": "changed",
                        "baseline": before,
                        "current": after,
                    }
                )
    return findings


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--c-file", required=True, type=Path)
    parser.add_argument("--lib-file", type=Path)
    parser.add_argument("--baseline", type=Path, help="compare against this extraction")
    parser.add_argument(
        "--freeze-spec",
        help="comma-separated function names whose specs are frozen; omit to freeze all",
    )
    parser.add_argument("--out", type=Path, help="write the extraction here")
    args = parser.parse_args(argv)

    surface = extract(args.c_file, args.lib_file)
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(surface, indent=2, sort_keys=True), encoding="utf-8")

    if args.baseline:
        frozen = (
            [name.strip() for name in args.freeze_spec.split(",") if name.strip()]
            if args.freeze_spec
            else None
        )
        findings = compare(
            json.loads(args.baseline.read_text(encoding="utf-8")), surface, frozen
        )
        print(json.dumps({"findings": findings}, indent=2, sort_keys=True))
        return 1 if findings else 0

    print(json.dumps(surface, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
