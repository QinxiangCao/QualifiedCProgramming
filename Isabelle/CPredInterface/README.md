# Isabelle Printer Interface

This package connects the native printer to the QCP Isabelle libraries. It
provides profiles, local notation, generation tools, and proof-package checks.

Generated witness abbreviations expand in proof statements, making their formulas
available directly to proof methods. Generated packages and the checker use
interface version 6. Regeneration preserves edited proofs.

Start with [Quick start](../docs/QUICKSTART.md). Implementers should read the
[interface reference](../docs/ISABELLE_PRINTER_INTERFACE.md) and
[file-generation rules](../docs/ISABELLE_PRINTER_FILE_GENERATION.md).

## Build and use

From the QCP repository root:

```powershell
.\scripts\build-isabelle.ps1 -Session SimpleC_Printer_Interface_Tests
.\scripts\generate-isabelle.ps1 --case LLM_bench/Algorithms/bubble_sort --output .tmp/bubble_sort
.\scripts\check-isabelle-generated.ps1 .tmp/bubble_sort --mode goals
```

Linux uses the corresponding `.sh` scripts. Generate an independent strategy with
`generate-isabelle.* --kind strategy` and an input and session; imports and symbol bindings come from source annotations.

## Layout

| File or directory | Purpose |
| --- | --- |
| `IsabellePrinterPrelude.thy` | Shared imports, profiles, and local notation |
| `Printer_Integer.thy` | Integer division, powers, and shifts |
| `Printer_Indexed_Values.thy` | Tag-indexed values and restricted quantifiers |
| `Printer_External_Syntax.ML` | Checked input-only local spellings for external terms |
| `Printer_String_Instances.thy` | Fixed source literal pools shared by BE/LE at each architecture |
| `tools/` | Generation, package checks, proof parsing, diagnostics, and strategy heap reuse |
| `config/` | Profiles, symbols, and registered cases |
| `Tests/` | Interface and generation tests |

Public commands are in the repository's `scripts/` directory. Agent-specific
implementation is in `.agents/scripts/vc-proving/isabelle_backend/`.

Completed program and strategy runs archive `ISABELLE_GOALS.tsv`,
`ISABELLE_FILES.tsv`, `GENERATION_TOOL.json`, and any `SUPPORT_INPUTS.json` or
`LIBRARY_SUPPORT_INPUTS.json`, plus strategy `STRATEGY_TASK.json`, under their run reports and remove
them from the formal package. The `.thy` files and `ROOT` remain ordinary build
inputs. Pending and failed packages keep their metadata.
`HEADER_OWNERSHIP.json` is deliberately retained: it records shared header owners,
source dependencies and generated-definition identities needed for safe replay.

Shared theories supplied by named sessions are imported from those sessions.
Case-owned local helper theories stay with their case. Isolated checks may stage
temporary copies; publication copies only the local inputs needed by the package.
Shared source files remain part of input validation even when no copy is published.
Use repeatable `--header-owner-package <directory>` to select an existing header
owner outside the registered package set. Reuse validates the parsed definition
fingerprint as well as source bytes, ABI and owner theory hashes. Different macro
contexts cannot silently reuse incompatible header datatypes or layouts.

Recheck a source-only package with `--input-source path/to/case.c`; pass the same
`--include` and `--extra-arg` options used for generation when needed. Metadata is
regenerated in an isolated directory and checked against the published proofs.
`--binary-dir`,
`--explicit-types`, and `--no-strategy-gen` retain their generation meanings.
Within the development workspace, strategy source identities can also come from
their completed-task report archives. Lookup verifies the task identity and the
current package digests. A distributed source-only package uses `--input-source`.

For an existing completed run, use
`controller.py --main-root <root> cleanup-generated --run <run>`.
This records a fresh check of the current source, contract and proofs before
recoverable cleanup, preserving the run's existing reports.

## Profiles and source annotations

Use `Import Isabelle imports ...`, `Import Isabelle unbundle ...`, and
`Printing Isabelle Name ...` in C/header annotations. The shared `Extern Coq`
declarations and `include strategies` provide logical symbols and strategy inputs.
Actual definitions live in the imported `.thy` library.

The four profiles are described in [PROFILES.json](config/PROFILES.json).
Their `_String` variants use the fixed source naive pool at the selected
architecture. The generic library interface accepts explicit pool operations.
Checks report the imported source contracts, including
the string contract's empty-pool limitation.
[cases.json](config/cases.json) provides named generation shortcuts, including
their inputs, sessions, support files and availability. For other annotated
inputs, use `--input`, `--session` and the required include paths, or initialize
a controller run. Each case library must match the selected profile's operations.

## Proofs and strategies

Auto and manual templates initially contain `sorry`. Use `goals` for type checking,
`templates` for loading, `project` for the QCP trust policy, or `strict` for complete
kernel proofs. See [Validation](../docs/VALIDATION.md).

## Concurrent checks

Package and case-library checks use Isabelle2025-2's private build output. The
current check writes its heap, database and logs below its isolated audit
directory; unchanged parent heaps are read from the normal user/system locations.
Library audit copies use the system temporary directory, independently of deep
controller report paths, to keep Windows SQLite output paths short.
Temporary output is removed after confirmed cleanup. An audit with unconfirmed
process cleanup is retained for investigation. Diagnostic logs requested by the
caller remain in the report directory.

Private execution checks parent freshness before creating a build job, where
Isabelle's output cleanup would otherwise run. It also rejects a check-session
name already present in public heap/log directories. Dependency changes during a
check fail the check; they never authorize deleting or rebuilding a shared parent
under a read permit.

`QCP_ISABELLE_CHECK_JOBS` accepts `1` or `2` (default `2`). Checks share two
execution slots per user heap store. A serial check reserves both slots; a
parallel check reserves one. Missing or stale parents are prepared exclusively,
after existing readers finish. Parent preparation does not change proof checks.
Use `QCP_ISABELLE_CHECK_JOBS=1` when memory is limited; parallel checks load
separate Isabelle processes and can require substantially more memory.

`build_runtime` in the checker report separates queue, shared preparation and
private execution time. Queue and execution limits use
`QCP_ISABELLE_QUEUE_TIMEOUT_SECONDS` and `QCP_ISABELLE_EXEC_TIMEOUT_SECONDS` in the
agent workflow. Cancelling a command reclaims only its Windows Job or Linux
systemd service. Unconfirmed cleanup blocks that slot and parent updates, not an
unrelated reader. Do not run independently managed shared-heap builds against
the same store concurrently; incomplete process records remain blockers.
All concurrent callers must use the same Isabelle user configuration and
component paths for a shared heap store. Different symbolic source paths can
invalidate parent heaps even when they refer to identical files.

On Windows, interrupted checks can recover automatically when the recorded owner
and guardian process identities have exited and their Job is empty or destroyed
in the recorded Windows session. Recovery records a failed command with confirmed
cleanup; it does not accept a proof. Missing identities, access denial, or a
different Windows session remain blockers. Records without these identities
cannot establish cleanup automatically.
Heap-local coordination records live under `ISABELLE_HEAPS/.qcp-checks/`, so
different process-log directories cannot hide an unfinished reader. Do not delete
these records to bypass a cleanup failure. The report's `command` records build
arguments; the private builder executes them through the Scala API. Repeat a
check through the package-check entry point, not by running those raw build
arguments against shared heaps.

Strategies are independent packages. All loaded external strategy libraries
contribute correctness interfaces by default. `--no-strategy-gen` omits those
requirements; it does not prove the rules correct.

Strict strategy parent heaps reuse an explicitly imported library's original
theory identity when a local support copy has identical bytes and its session
is uniquely identified by the registered ROOT directories. Different contents
or ambiguous owners are rejected. The ancestor's facts remain in the oracle
audit; this reuse does not omit library checks or alter proof obligations.
Replayed ancestor sessions use the same content-checked cache paths during
parent preparation and the consuming check, including mathematical libraries
whose strategy correctness interface is not required by that case.

Regeneration preserves edited proofs and reports target changes. Libraries are
provided only when needed; one optional `<case>_proof_lib.thy` holds proved helpers.
Workers edit copies; the controller publishes accepted files.

See [Representation conditions](../docs/REPRESENTATION_CONDITIONS.md) for dependent
values, GlobalStrings, floating-point normalization, and other semantic limits.
