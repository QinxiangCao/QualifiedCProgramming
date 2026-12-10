# Verification Examples

Cases contain generated goals, proofs, optional libraries, and an independent
ROOT. Generation manifests are archived under the run reports after successful
final checking. Cases are not part of the global strict library build.
Development-only generation experiments and workflow-validation cases belong in
an isolated workspace or maintenance storage, not in these formal case directories.
Case-library functional tests remain in their designated `Tests/` directories.

| Directory | Contents |
| --- | --- |
| `LLM_bench/Algorithms/` | Algorithm cases and case-specific libraries |
| `LLM_bench/Codeforces/` | Codeforces cases and [shared interfaces](LLM_bench/Codeforces/README.md) |
| `QCP_demos_LLM/`, `QCP_demos_human/` | Demonstration cases |
| `QCP_demos_tutorial/` | Tutorial cases, including the Given examples |

A case may provide `<case>_lib.thy` for definitions and library theorems, and one
`<case>_proof_lib.thy` for additional proved helpers. Empty library files are not
required. Independent sessions may share a theory basename; a combined import
graph must remain unambiguous.

For new controller runs, a source directory whose name matches the case name
is reused when it contains exactly one C file. Otherwise, the controller adds
a case subdirectory. Each run records this choice; existing run paths do not change.

Strategies live under their source owner's `Strategies/<name>/` directory.
Common verification strategies use `Isabelle/Verification/`; standard-library
strategies use `Isabelle/stdlib/`.

Use [Quick start](../docs/QUICKSTART.md) to generate a fresh package and
[Validation](../docs/VALIDATION.md) to check completion. Current generation reads
`Import Isabelle` and `Printing Isabelle Name` annotations from C/header files;
there is no per-case TSV input. Generated packages use interface version 6.
Package loading alone does not establish proof completion. A proved manual may still depend on
registered external-auto facts.
