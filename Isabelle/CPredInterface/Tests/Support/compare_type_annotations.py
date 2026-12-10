"""Check exact typed-term equality and deterministically minimize expression annotations."""
from pathlib import Path
import argparse
import hashlib
import json
import re
import shutil
import subprocess
from proof_manifest import tokens
from check_generated import isabelle_path

ISA = Path(__file__).resolve().parents[3]


def ml_string(source):
    # Decimal byte escapes avoid Isabelle symbol processing inside ML strings.
    return '"' + ''.join(chr(b) if 32 <= b < 127 and b not in (34, 92)
                         else "\\" + f"{b:03d}" for b in source.encode("utf-8")) + '"'


def definitions(text):
    ts = tokens(text)
    result = []
    for i, (word, _, _) in enumerate(ts):
        if word != "definition":
            continue
        if ts[i + 2][0] != ":" or ts[i + 3][0] != ":":
            raise ValueError("expected explicit definition signature")
        if ts[i + 5][0] != "where":
            raise ValueError("unsupported definition header")
        body = ts[i + 6][0]
        if not body.startswith('"'):
            raise ValueError("expected quoted defining equation")
        result.append((ts[i + 1][0], ts[i + 4][0], body[1:-1]))
    return result


def annotation_spans(source):
    """Only expression constraints: retain binder, definition and locale declarations."""
    result = []
    # HOL character-list literals are inner syntax, not outer quoted strings.
    # Mask their content without changing offsets before scanning constraints.
    masked = re.sub(r"''.*?''", lambda m: " " * len(m.group()), source, flags=re.S)
    ts = tokens(masked)
    binder_headers = []
    for binder in re.finditer(r"\\<(?:forall|exists|lambda)>|\b(?:ALL|EX)\b|[∀∃λ]", masked):
        depth = 0
        for token, first, last in ts:
            if first < binder.end():
                continue
            if depth == 0 and (token == '.' or token.endswith('.')):
                binder_headers.append((binder.start(), last))
                break
            if token in ('(', '['):
                depth += 1
            elif token in (')', ']'):
                depth -= 1
    for i in range(len(ts) - 2):
        if ts[i][0] != ":" or ts[i + 1][0] != ":":
            continue
        if any(first <= ts[i][1] < last for first, last in binder_headers):
            continue
        depth = 0
        for token, first, _ in ts[i + 2:]:
            if token in ("(", "["):
                depth += 1
            elif token in (")", "]"):
                if depth == 0:
                    a = len(source[:ts[i][1]].encode("utf-8"))
                    b = len(source[:first].encode("utf-8"))
                    result.append((a, b))
                    break
                depth -= 1
            elif depth == 0 and (token == "." or token.endswith(".")):
                break
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--reference", type=Path, required=True)
    p.add_argument("--candidate", type=Path, required=True)
    p.add_argument("--output", type=Path, required=True)
    p.add_argument("--directory", action="append", default=[])
    p.add_argument("--timeout", type=int, default=600)
    p.add_argument("--isabelle-command", nargs=argparse.REMAINDER)
    args = p.parse_args()
    output = args.output.resolve()
    if output.exists() and any(output.iterdir()):
        p.error("output must be empty; generated packages are not modified")
    old = definitions(args.reference.read_text(encoding="utf-8"))
    new = definitions(args.candidate.read_text(encoding="utf-8"))
    if [(n, s) for n, s, _ in old] != [(n, s) for n, s, _ in new]:
        p.error("definition identities, order or signatures differ")
    output.mkdir(parents=True, exist_ok=True)
    stem = args.candidate.stem
    root = (args.candidate.parent / "ROOT").read_text(encoding="utf-8")
    sessions = " ".join(re.findall(r"^\s+sessions\s+(.+)$", root, re.M))
    name = "Printer_Types_" + hashlib.sha256(str(output).encode()).hexdigest()[:12]
    entries = []
    for (leaf, _, reference), (_, _, candidate) in zip(old, new):
        ranges = annotation_spans(candidate)
        entries.append("(" + ", ".join([ml_string(leaf), ml_string(reference),
            ml_string(candidate), "[" + ",".join(f"({a},{b})" for a, b in ranges) + "]"]) + ")")
    module = Path(__file__).with_name("Type_Annotation_Check.ML")
    theory = f'''theory Printer_Type_Check
imports {stem}
begin
ML_file "{isabelle_path(module)}"
context {stem}.{stem}_Operations
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle simplec_c_notation
ML \\<open>
Type_Annotation_Check.run @{{context}} (Resources.master_directory @{{theory}})
  [{",\n".join(entries)}];
\\<close>
end
end
'''
    (output / "Printer_Type_Check.thy").write_text(theory, encoding="utf-8")
    (output / "ROOT").write_text(f'session {name} = SimpleC_Printer_Interface +\n options [quick_and_dirty=false, threads=1, parallel_proofs=0]\n' +
        (f' sessions {sessions}\n' if sessions else '') + f' directories "{isabelle_path(args.candidate.parent)}"\n theories Printer_Type_Check\n', encoding="utf-8")
    command = args.isabelle_command or [shutil.which("isabelle") or "isabelle"]
    command += ["build", "-o", "quick_and_dirty=false", "-o", "threads=1", "-o", "timeout=" + str(args.timeout), "-d", isabelle_path(ISA)]
    for directory in args.directory + [output]:
        command += ["-d", isabelle_path(directory)]
    command += [name]
    hashes = {str(path.resolve()): hashlib.sha256(path.read_bytes()).hexdigest()
              for path in (args.reference, args.candidate, module, Path(__file__))}
    run = subprocess.run(command, capture_output=True, text=True, encoding="utf-8", errors="replace")
    (output / "build.log").write_text(run.stdout + run.stderr, encoding="utf-8")
    changed = any(hashlib.sha256(Path(path).read_bytes()).hexdigest() != value for path, value in hashes.items())
    result = dict(returncode=1 if changed else run.returncode, command=command, inputs=hashes, definitions=len(old),
                  reference_annotations=sum(body.count("::") for _, _, body in old),
                  candidate_annotations=sum(body.count("::") for _, _, body in new),
                  status="failed", criterion="exact typed terms; no simplification or proof search")
    if result["returncode"] == 0:
        result["status"] = "exact-typed-terms-and-one-deletion-minimal-experiment"
        result["rows"] = (output / "TYPE_ANNOTATIONS.tsv").read_text(encoding="utf-8").splitlines()
    (output / "result.json").write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({k: v for k, v in result.items() if k not in {"command", "inputs", "rows"}}, ensure_ascii=False))
    return result["returncode"]


if __name__ == "__main__":
    raise SystemExit(main())
