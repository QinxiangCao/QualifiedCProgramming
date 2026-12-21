# Cao Shuyuan NOIP import and proof refresh, 2026-12-10

## Imported content

- Source archive: `曹书源NOIP.rar`; checksum and per-file provenance are in
  `caoshuyuan-import.json`.
- 53 cases, containing 53 C files, 267 Rocq files, 53 problem statements,
  and one local header. All 374 archive files are retained.
- Sources use `QCP_examples/LLM_bench/NOIP/y<year>/<problem>/`; proofs use
  the corresponding `Rocq/examples/LLM_bench/NOIP/` directory and namespace.
- P2822, P5019, and P5020 are alternative implementations under
  `caoshuyuan/`, with their own Rocq namespaces. Existing implementations
  remain in their original directories.
- P2118 and P2239 had unrelated archive statements. These are retained as
  `archive_problem.md`; corrected identification and source links are in
  `problem.md`.

## Main integration

The review branch incorporates remote main `b0f35ad91` and local main
`c16f01293`. The latter contains an additional tutorial correction.

P1004, P1018, P1026, and P2822 have different native multidimensional-array
implementations on the review branch. Their C, goal, automatic proof,
manual proof, and libraries were retained together during conflict
resolution. Main's goals for the older flattened implementations cannot
be substituted for these goals. P1034 uses main's refreshed proof set,
consistently retaining the review branch's `MinimumRectangleCoverArea`
specification name.

The integration updates standard-library imports to `Stdlib`/`Corelib`,
uses the current `Extern` annotation syntax, and redirects shared headers
and strategy imports to the current verification library. The removed
`char_array_def.h` includes are replaced by the verifier's built-in
CharArray support. Legacy array-shape strategy obligations retain the
existing strategy implementation from P1311 in `LegacyStrategies/`.

## Initial import validation (before the proof refresh)

- Every file in the archive has a recorded destination.
- All imported local C/H include paths resolve after migration. A static
  scan of direct `SimpleC.EE` and `SimpleC.Verification` imports found only
  the missing P7116 dependency listed below.
- Comparison after removing comments, include directives, and whitespace
  found no executable C differences in the 53 imported cases.
- This is an import and main integration, not a new VC-generation run.
  Imported and branch-specific obligations have not been regenerated.
- The imported automatic proof files contain 5,612 existing `Admitted`
  commands. Imported manual proofs and case libraries contain none.
  Module-signature `Axiom` declarations are not counted as implementation
  proof holes. Successful compilation alone would not establish that all
  obligations have kernel-checked proofs.

The compilation command uses Rocq 9.1.0 and Dune from `D:/Coq9.1.0/bin`:

```powershell
$env:DUNE_REAL = 'D:\Coq9.1.0\bin\dune.exe'
.\dune.cmd build -j 2 Rocq/examples/LLM_bench/NOIP
```

The pre-existing untracked example directories `MedianBench`, `cat10`,
`digit_frequency`, `oj1`, `sg2`, `sum2`, and `vfs2` have old `coq.theory`
stanzas. They were temporarily excluded from the local build scan; their
contents were preserved and `Rocq/examples/dune` restored afterwards.

The build confirmed `Unable to locate library` for P7116's `walk_lib`
(the failing Rocq subprocess exited with code 1). After this failure was
confirmed, the remaining build was stopped; the overall command did not
complete. The log is retained locally at
`.tmp/noip-import-20261210/build-noip.log`. This is not a successful full
NOIP build, nor an exhaustive inventory of proof migration failures.
The actionable missing-file checklist is `missing-dependencies.md`.

## Original missing dependency and supplementary archive

P7116's `walk_compact_lib.v` requires
`SimpleC.EE.LLM_bench.NOIP.y2020.P7116.walk_lib`. The archive and repository
did not contain `walk_lib.v`. The supplied files were retained with this
dependency explicit; no placeholder library or axiom was added.

The later `曹书源NOIP(1).rar` supplies this library and corrects the P2118
and P2239 statements. Its other 372 files are byte-identical to the original
archive, with no deletions. The new library's direct project imports,
`AUXLib.ListLib` and `SumLib.ZRange`, both exist. The initial review did not
apply these files; all three corrections were subsequently imported on
2026-12-11, including the library with only `Coq` to `Stdlib` import adaptation.
Its checksum and changed-file hashes are recorded in
`caoshuyuan-import.json` under `supplementary_archive_review`.

## Proof refresh with the updated Windows tool

The updated official Windows package was downloaded and its published
SHA-256 checksum verified. Package checksum:
`b7e016293347138c4ec7f29f76367d65e87f08091886b49406235f65fb436e4f`.
Installed `symexec.exe` checksum:
`f3a1d2cba778dc7e88c0c9203226971c708122c4d1c984121d98830708baa1e0`.

All 52 imported cases other than P7116 were regenerated directly, without
the controller. `scripts/generation_tasks.py` maps the problem-ID source
filenames to the original proof module stems. P7114, P7115, P11361, and
P11362 explicitly resolve the current built-in strategies. P2118 removes
a duplicate `abs.c` include because the included `gcd.c` already declares
the same function. No executable C code or contract was changed in this
refresh, and the existing mathematical definitions in case libraries were
preserved.

Manual proofs were updated for the new binders, hypothesis numbering,
existential order, split order, and newly exposed prefix/update obligations.
Shared mathematical steps use proved helper lemmas. No placeholder proofs
or extra axioms were introduced into manual proofs or case libraries.

A second independent generation into isolated directories checked the
current C files: 52/52 succeeded, the source hash stayed unchanged during
each run, and all 156 goal/auto/goal-check files matched byte for byte.
Local receipts are in `.tmp/noip-direct/fresh-generation-check.json`.
The manual/library scan covered 106 files and found no forbidden lemmas,
forbidden tactics, `Admitted`, `admit`, `Axiom`, or `Abort` commands.

Final Dune integration passed with exit code 0 for all 52 explicit
`<proof-directory>/<stem>_goal_check.vo` targets. Every current case `.v`
file matches its compiled `_build/default` source and has a corresponding
current `.vo`. The local target list and log are
`.tmp/noip-direct/final-build-targets.json` and
`.tmp/noip-direct/final-build.log`. The build used Rocq 9.1.0,
`DUNE_CACHE=disabled`, and `dune.cmd build -j 6` with those targets.
P7116 was excluded; Dune's dependency scan still reports its missing
`walk_lib` as a warning. The temporary example-directory exclusions were
restored after verification, preserving the user's untracked examples.

The refreshed automatic proof files contain 5,002 generated `Admitted`
placeholders. The scope above is the manual-proof migration and compilation
of the resulting modules; a successful goal-check build does not turn
those automatic templates into assumption-free proofs. Generated files
are retained exactly as emitted, including their trailing whitespace.

## Supplement import and P7116 refresh (2026-12-11)

All three corrections from `曹书源NOIP(1).rar` have been imported: the full
P2118 and P2239 statements, and P7116's missing `walk_lib.v`. The original
incorrect statements remain in `archive_problem.md`. The library changes
only its standard-library imports from `Coq` to `Stdlib`; its mathematical
definitions are unchanged. The archive checksum, source hashes, destinations,
and imported working-tree hashes are recorded in `caoshuyuan-import.json`.

P7116 now explicitly resolves the current built-in strategy paths, including
the corresponding generator mapping. Its executable C and contracts are
unchanged. Goals and automatic proofs were regenerated directly with the
same updated Windows tool recorded above. Manual proofs were migrated for
the new binders, hypothesis order, and spatial/pure goal order. Array
initialization and interpolation product updates now prove the new prefix
properties directly. No controller
run, placeholder proof, extra axiom, or specification weakening was used.

An independent second generation succeeded with the C hash unchanged. All
three generated files (`goal`, `proof_auto`, and `goal_check`) match the
current case files byte for byte. The local receipt is
`.tmp/noip-direct/p7116-fresh-generation-check.json`.

The case's 730 top-level obligation declarations are covered by the generated
automatic and manual proof modules, without duplicate proof names. Its 689
manual lemmas (including split subgoals) and two case libraries contain no
`Admitted`, `admit`, `Axiom`, `Abort`, or forbidden lemma/tactic usage. The
generated automatic template retains 561 `Admitted` commands. These remain
explicit assumptions; compilation is not a claim of assumption-free
verification. Audit details are in `.tmp/noip-direct/p7116-proof-audit.json`.

The final Dune build passed with exit code 0 for all 53 imported cases'
explicit `goal_check.vo` targets, including P7116. All 268 current case
source files match their compiled `_build/default` copies and have current
`.vo` files. The build used Rocq 9.1.0, `DUNE_CACHE=disabled`, and
`dune.cmd build -j 2`; the temporary exclusions of pre-existing untracked
examples were restored afterwards. Local evidence is recorded in
`.tmp/noip-direct/p7116-final-build-targets.json`,
`.tmp/noip-direct/p7116-final-build.log`, and
`.tmp/noip-direct/p7116-final-audit.json`. Across all 53 cases, the generated
automatic templates contain 5,563 `Admitted` commands.
