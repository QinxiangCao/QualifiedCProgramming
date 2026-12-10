# Isabelle backend role conventions

This document replaces Rocq-specific syntax, artifact and tool conventions only. The unified controller retains ownership, reports, retries, frozen specifications, pause/resume and publication authority. Follow the backend, exact paths and commands in the current handoff.

The Linux backend runs natively. Docker is only an optional isolated test environment.

Final checking regenerates a fresh manual and compares declaration identities,
order, complete statements, registrations, contexts and non-proof commands.
Only proof bodies, controlled helper imports and permitted omitted split drafts
may differ. This structural comparison does not replace kernel proof checks.

After successful program or strategy completion checks, the controller archives
the two generated TSV files, `GENERATION_TOOL.json`, and any `SUPPORT_INPUTS.json`
or `LIBRARY_SUPPORT_INPUTS.json`, plus `STRATEGY_TASK.json` for strategies, under
`reports/<run>/final-check/generated-metadata/`
and removes those metadata files from
the formal package before recording `done`. Unfinished packages retain metadata.
Recovery preserves the original bytes and refuses conflicts with external edits.
For an existing completed run, `cleanup-generated --run <run>` performs a new
check and recoverable cleanup without rewriting historical success reports.
Source-only package checks regenerate temporary metadata, using the published
proofs. Standalone checks require `--input-source` and any original include or
generation options; controller calls obtain them from the task. Ordinary library
ROOT directories do not trigger strategy replay merely because they lack TSVs.
Strategy replay uses byte-checked, stable cache source locations for both the
strict parent heap and its consumers. Published inputs are still checked for
changes. Hidden cache directories are excluded from case-library discovery.

## Strategy files and task paths

Formal strategy packages follow source ownership, with one `Strategies/<source-stem>/` directory
and ROOT per strategy, without a version suffix. `QCP_examples/verification/` maps to
`Isabelle/Verification/` (`builtin/` becomes `BuiltIn/`); `QCP_examples/stdlib/` maps to
`Isabelle/stdlib/`; other sources map to the corresponding directory under `Isabelle/examples/`.
For example, array2 proofs belong in `Isabelle/Verification/Strategies/array2/`.

Independent runs retain input versions, owners and acceptance records. During a run, `STRATEGY_TASK.json`
binds files to a source, version, run, profile and session. Completion archives it with the generation
metadata; reuse reads the report archive and verifies the current package digests. Two unfinished
version tasks cannot own the same destination. A completed owner's proof text may be preserved only
when the new formal contract is byte-identical; the new run still requires independent acceptance.
Changed goals preserve formal proofs and save candidates in the run's `strategy-goal-review/` directory.
Unregistered files and different profiles are not silently adopted.

Strategy packages are not
automatically added to global ROOTS; worker copies remain in run-local proving directories.

Completed-task identities come from committed cleanup archives in
`reports/<run>/final-check/generated-metadata/` or a separately archived
`reports/<run>/strategy-publication.json` binding. Lookup checks the completed task, source,
profile, session and current file digests; ambiguous matching owners are rejected.
`reports/strategy-publications/` selects the current publication for each formal directory.
Completion updates this registration so repeated tasks can reuse identical proof bytes
while retaining distinct task identities.
Published `PUBLIC_STRATEGY_PACKAGE.json` records identify proof sources and profiles, not completion.
Without local history, a new task may retain source text after checking hashes, profile, session and
unchanged generated goals; it still requires independent acceptance and cannot inherit `done`.
Published cases provide
`STRATEGY_DEPENDENCIES.json`; the public package checker reads it when no explicit `--directory`
is supplied. Relocation does not refresh source inputs or certify a changed current source.

## Annotation

When a case is known not to need case-specific mathematical definitions or interfaces, initialize it
with `--formal-case-lib-policy absent`. Possible proof-helper lemmas alone do not require a case library.
Use `present` for an existing library and `create` when annotation authoring needs one. Shared defaults
are unchanged; existing or frozen libraries, including meaningful import-only files, are not deleted.

The case library is `<case>_lib.thy`, beside the generated theories. With `create`, the annotation owner fills the theory skeleton with actual definitions and complete proofs, without `sorry`, new axioms or extra semantic assumptions. Use `Import Isabelle` for imports and local bundles. Use imported short names by default; add `Printing Isabelle Name` only for a different target name, an actual ambiguity, or required instance arguments. Check that names resolve to the intended interfaces. Edit only assigned C/header annotations and library files; preserve executable C and frozen specifications.

Predicates defined in a fixed profile's operation context already use the fixed
CNotation operations. Do not apply those predicates to already-fixed operations
such as `eval_addr_expr`. Resolve imported same-name predicates directly; retain
printing overrides only for real renaming, ambiguity or genuine instance inputs.

Use the supplied `check-proof` and `symexec` commands. Do not substitute Coq or Dune for Isabelle checks.

Worker copies may contain an empty proof-library seed. Merging publishes and imports a new proof
library only when groups actually add proved helper lemmas. An existing default empty seed is
omitted too: the manual imports its goal directly, and recoverable publication removes the empty
file. Additional imports or any body commands are preserved; absence of lemmas alone is not an
emptiness test. Worker copies, historical state and old receipts are not rewritten.

## VC checking

Use the generator manifest and current theories to identify primary, split, auto and manual obligations. Assign every manual primary exactly once. Analyze the splits first: when all are provable, `proof_mode: "aggressive_pre_process"` requires ordered `split_strategies` for every split. Otherwise analyze the complete primary using `proof_mode: "LLM_pre_process"` and a nonempty `strategy`. Do not specify a Rocq preprocessing tactic. Where the primary is the original goal disjoined with a strategy-processed goal, either branch suffices. A false unused split does not make the primary false. The aggressive_pre_process route must still assemble and prove the primary contract field. Only add `print_state` to the assigned debug copy and use `debug-proof`.

The source Rocq routes select the original branch with `LLM_pre_process` and the strategy-processed branch with `aggressive_pre_process`. Isabelle's `LLM_pre_process/aggressive_pre_process` labels identify proof-plan routes; they do not invoke these Rocq tactics. Both routes prove the complete generated primary obligation. Split strategy keys and their order must exactly match the current generated split list.

For parent-failure reviews, distinguish mathematical gaps from build or audit defects. If accepted groups remain applicable and only tooling failed, use the existing structured `infrastructure` blocker, retaining the original groups and diagnostics. After repair, main uses `retry-parent` for a fresh full check rather than changing mathematical specifications to avoid the tooling failure.

## Group worker

Prefer `sepcon`, `emp`, judgments and resource laws from the current operation/rules
context. Before reusing a proof, check that its carrier, join, unit, storage and
assertions use the current profile's actual instances. Refer explicitly to `FunAssertion.SL` or another actual
model only when the proof needs its state representation or model-specific
properties, and verify that it matches the current context. Use the actual owner
when a qualified unfolding fact is needed. Do not repair type clashes with casts,
extra assumptions or changes to witness statements.

Edit only assigned proof bodies, using `by`, structured Isar or `apply … done`. Preserve statements, contexts, instances and theorem-collection registration. Add proved lemmas only to the helper copy specified by the handoff, retaining the exact `__<group_id>` lemma suffix for ownership. Programs normally use `<case>_proof_lib.thy`; strategies use `<case>_strategy_proof_lib.thy`. A program uses `<case>_program_proof_lib.thy` when an imported strategy ancestor already owns the normal name. Each task has at most one auxiliary theory, with its identity fixed when the proving task is created; prepared tasks retain their existing identity. The controller combines additions in group order, rejects name conflicts and imports the resulting theory once. Preserve existing helper declarations. Do not modify mathematical definitions, imports or semantic assumptions.

Acceptance removes other groups' manual facts from the isolated theory. Generated auto facts remain explicit external-prover trust. Development loading is not proof acceptance. The owner writes the existing terminal report last, stops writing, and leaves acceptance, merging and canonical publication to the controller.

Only `split_goals` selected by `proof_mode: "aggressive_pre_process"` are required owned proofs. In the LLM_pre_process route they are analysis metadata. During copy preparation the controller omits unselected split drafts whose body is still `sorry`; they export no facts. Completed split proofs and all goal definitions remain unchanged. Workers must not add or remove declarations or change routes. Leave other groups' proofs unchanged; acceptance removes them from the isolated check. Final manual and helper files still reject both `sorry` and `oops`.

Check the source declaration kind and exact owner before using unfolding facts. Format 6 witness abbreviations expand when statements are read. For library definitions, use the unfolding facts actually provided by their declarations, with qualified names for locale-owned definitions.

For primary obligations, fix quantified variables and premises before instantiating proved split facts. Do not add an equation such as `0 = f 0` directly to `simp`: rewriting a constant into an expression containing itself can cause recursive simplification. Use it as a proposition or perform an explicitly directed replacement at a specific occurrence.

For shallow assertions represented by sets, unfolding `derivable1` may expose pointwise quantification while resource lemmas use subset inclusion; align these forms with `subset_iff`. When weakening erases a stored value or another parameter from the conclusion, instantiate the intermediate assertion explicitly or supply the appropriate inclusion fact. Do not expect `simp` to reconstruct an erased choice, and preserve the source resource direction and conditions.

## Completion

Isabelle checks have separate queue and execution budgets: `QCP_ISABELLE_QUEUE_TIMEOUT_SECONDS` and `QCP_ISABELLE_EXEC_TIMEOUT_SECONDS`, each defaulting to 1800 seconds and requiring a finite positive value. Execution starts after resource admission; generation retains its own budget. `QCP_ISABELLE_CHECK_JOBS` accepts `1` or `2` (default `2`); select `1` when memory is limited. Two execution slots belong to each user heap store, including callers from other workspaces; serial checks reserve both slots. Public cancellation pauses the run, not an individual check. Freeze inputs; a timeout is not a mathematical counterexample.

Package and case-library checks use `CPredInterface/tools/private_build.py` and the Isabelle2025-2 Scala `private_dir` API. Current heaps, databases and logs are private to the audit copy; existing user/system parents are read in place. Parents are validated under a read permit before and after checking. Missing or stale parents request exclusive preparation and wait for readers. Cache hashes and receipts also use read permits. Resource records live under `ISABELLE_HEAPS/.qcp-checks/`, independently of process-log directories. Distributed engines and shared build-database servers are not supported. Audit copies are removed only after confirmed cleanup; unconfirmed copies remain for investigation. Requested diagnostic logs remain in the report directory.

Private execution guards `Build_Process.start_session` before a build job can clean output. It rejects changed parents and collisions with public check-session outputs. This entry point uses the pinned Isabelle2025-2 scheduling API, dependency analysis and build jobs.

The checker report's `build_runtime` separates resource queue, shared preparation, private execution and total time. Outer `runtime`/`*-runtime.json` also record command budgets and outcome. Queue timeout launches no Scala build; execution timeout, cancellation and proof failure remain distinct. A previous successful receipt cannot establish success for a new attempt.

The outer child-controller timeout for strategy-template preparation accounts for registered task count and bounded generation, registry waiting and checks, covering the independent inner limits. Native generation and individual checks have their own limits; the aggregate outer cap is not a per-check execution allowance.

OS file locks and FIFO admission protect resource permits. Timestamps and owner metadata are diagnostics, not authority to steal a lock or terminate another task. Where recovery is authorized, main may use public pause, cleanup and resume with the same owner/attempt. Inputs stay frozen until cancellation finishes; changed copies require rechecking. Recovery permission does not authorize resumption after an explicit request to stop.

The Isabelle-only runner `isabelle_backend/process.py` creates Windows processes directly inside a non-breakaway Job Object with kill-on-last-handle-close. Normal completion, cancellation and timeout require zero active members; child processes do not inherit the Job handle. On Linux, each command runs in a separate systemd transient service with `KillMode=control-group` and `SendSIGKILL=yes`. Its main process monitors the caller through a pidfd. Caller exit stops the main process; systemd reclaims remaining descendants even if that main process is killed. Changing a POSIX session or process group does not leave the service cgroup.

Linux requires an available user systemd manager and user D-Bus session, `systemd-run`, `systemctl`, pidfds and cgroup v2. Check both `systemctl --user is-system-running` and `systemd-run --user --wait --pipe --collect /usr/bin/true`; the first alone does not establish service-start capability. Explicit `QCP_ISABELLE_SYSTEMD_MODE=system` is for already-authorized system-manager environments and preserves the caller's UID/GID. There is no automatic elevation, service installation or process-group-only fallback. A missing manager/bus or failed service start returns tooling error125, not a mathematical failure. The original environment crosses a private mode-0600 temporary input consumed and deleted by the service, never a receipt or command-line dump. Regular-file logs avoid inherited pipe readers surviving cancellation.

Process records live in temporary `qcp-isabelle-processes-v1/`, or the private directory selected by `QCP_ISABELLE_PROCESS_DIRECTORY` (mode0700 on Linux). Records identify the heap store, access mode, slots and private output. A live unrelated reader is not a leftover process. Unconfirmed cleanup blocks its slots and parent updates, but not an unrelated reader. A released lock, absent PID or unavailable Job alone does not prove cleanup. Records without resource identities remain blockers. Do not concurrently run independently managed shared-heap builds against the same store. Service-query failure is not an empty cgroup. Results expose `cleanup_incomplete` and `containment`.

This management covers commands using the Isabelle runner, not independently launched commands or pre-existing external services. Individual-check cancellation still needs a separate controller interface.

See the platform validation record. Windows includes real Isabelle2025-2 builds and isolated project/strict package replays. Linux includes default non-root user services, explicitly configured system services, actual systemd/cgroup abnormal-exit tests and same-version HOL kernel checks. This is not a full Linux SimpleC build. The privileged container is a test facility, not a production requirement; the user-service backend needs neither Docker nor a privileged container.

To identify a detached Poly/ML build worker, extract only its `ISABELLE_INIT_SESSION` path from Cygwin `/proc` and match the unique check session and temporary directory in that file. Do not print the whole environment. Recheck the Windows PID, creation time and build command before termination to prevent PID-reuse mistakes. Process name, nearby start time, shared heaps and high CPU usage are not sufficient authority; preserve editors and unrelated tasks. This manual identification is not automatic descendant containment.

FIFO requests hold OS lifetime locks; released locks identify dead requests without PID/age assumptions. Waiting writers prevent new readers from passing them. Existing readers must finish before shared parents can be updated. The build coordination lock protects registration and cleanup inspection only, not private execution. Strategy registration uses its workspace-local short lock; strategy-cache builds use the same exclusive heap-store permit as other parent updates.

Insert `print_state` only in an authorized diagnostic copy and use its supplied debug/development command. Templates receipts link `DIAGNOSTICS.json`, raw XML and `build.log`: ordered subgoals, complete typed terms, meta parameters/premises, assumptions, fixed/free/schematic variables and exact constants. HOL quantifiers remain in the full term rather than being conflated with meta parameters. Native syntax output and available simple mixfix descriptions assist notation inspection, not an exhaustive account of arbitrary translations.

Instrumentation adds support only inside temporary copies and preserves original `print_state` mode arguments. Context-only and unreached/export-failed checkpoints are explicit. Each diagnostic run has a distinct directory, source digests and offsets in decoded source text. Diagnostics do not prove goals; `--diagnostics-dir` is templates-only and cannot establish project/strict acceptance. The diagnostic ML template is not a production-session input.

Native Windows Isabelle reads the user's `.isabelle` configuration. If the current sandbox is already known to deny this access, request the required execution permission for the original handoff argv rather than repeatedly queueing the same known permission failure. Do not change command arguments or bypass path checks.

Distinguish goal typing, template loading, QCP completion and full kernel completion. QCP permits unchanged generated auto placeholders, but no placeholders in manual, helpers, case libraries or strategy proofs. Strategies require independent proofs, without program auto/manual dependencies. Follow the existing exact report schema.

Session-qualified imports use the library owned by that session's ROOT. Shared libraries remain in their owning sessions and contribute their source digests to input verification. Libraries owned by the session being generated, their local imports, and explicit local theory dependencies are copied into the package. Local copies must remain byte-identical to their sources. Conflicting local basenames and generated proofs, goals or proof helpers are rejected as library inputs.

When a local copy shares a basename with an explicit qualified import, package auditing reuses that ancestor identity only if a registered dependency ROOT uniquely identifies its session and both source files are byte-identical. It does not merge a second local theory of the same name. The ancestor remains covered by the actual-theory and full-fact oracle audits; receipts record the mapping and external source digest. Changed or missing inputs and ambiguous identities fail validation.

## Input versions and annotation retry

Generation and strategy-version fingerprints use tools from `bin/windows/` or `bin/linux/`. Strategy identity includes the actual generator digest and public production inputs, not ML files under library `maintenance/` directories. Changing maintenance-only material does not invalidate an otherwise identical strategy task.

### Historical feedback

For independently typed goals, never merge TYPE parameters to apply a split fact. A local fact inside an
anonymous context may retain its fixed split type. Use the theory-qualified exported polymorphic theorem
when instantiating at another goal type, discharging its exported premises with the existing RULES instance.
This does not authorize changing statements or adding laws.

Historical Isabelle VCs use the source annotation's archived manifest, never a current file selected by name.
The archive includes ROOT, generated-file hashes, producer metadata and annotated source/header inputs; a final
`ISABELLE_HISTORY.json` binds run, attempt, stage and raw file bytes. Partial equal-byte copies can resume;
conflicting history cannot be overwritten. Group feedback also checks assignment, statements and context.

Historical feedback requires a manifest and integrity evidence matching the archived theories.
Missing or mismatched inputs fail validation; current same-name goals and regenerated goals
cannot replace historical inputs.
The shared controller delegates to `isabelle_backend/history.py`; Rocq retains its parser and archival path.
Retries keep the annotation owner and comparison protocol. A repaired VC may become auto, but a resolved
comparison does not replace independent analysis, proof acceptance, publication or final checking.

Programs and strategies share source/header annotations. Import the common library through the strategy session; while generating that session the same qualified import is local. Keep the exact operation application consistent and independently check the library. Consumer sessions use the shared library directly; the owning session retains any required local support copies.
