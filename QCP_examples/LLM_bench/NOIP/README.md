# NOIP examples

The collection follows the repository's source/proof split:

- `QCP_examples/LLM_bench/NOIP/y<year>/<problem>/`: annotated C, local
  headers, and problem statements.
- `Rocq/examples/LLM_bench/NOIP/y<year>/<problem>/`: the case library,
  generated goals, automatic/manual proofs, and goal check.
- Logical prefix: `SimpleC.EE.LLM_bench.NOIP.y<year>.<problem>`.

The `y` prefix makes year directories valid Rocq module identifiers. The
annotated reference C files are now the canonical sources; their executable
code is identical to the former exercise versions. The full case libraries
replace the separate definition-only `lib.v` seeds. P1025, P1026, and P1031
retain their original lowercase Rocq file stems.

Included problems: 2000 (P1004, P1017, P1018), 2001 (P1025, P1026),
2002 (P1031, P1034), 2003 (P1039–P1041), 2004 (P1089–P1092),
2005 (P1051–P1053), 2006 (P1063–P1066), 2007 (P1096–P1099),
2015 (P2678), 2016 (P2822), and 2018 (P5019, P5020).

From the repository root, build the collection with Dune:

```sh
dune build Rocq/examples/LLM_bench/NOIP
```

On Windows use `./dune.cmd build -j 2 Rocq/examples/LLM_bench/NOIP`.
The collection is also a dependency of the `SimpleC.EE.LLM_bench` umbrella.

This layout migration checks compilation of the imported proof files. Some
upstream proofs contain `Admitted`; successful compilation does not certify
that those proofs are complete. `scripts/generation_tasks.py` preserves the
imported Rocq module stems when regenerating from problem-ID C filenames.

## Checking and regenerating the collection

Run these commands from the repository root with `spec-check` on `PATH`.
The first checks declaration coverage for each translation unit. The tests
check module names, generated files, library dependencies, proof declarations
and preservation of existing proofs during an isolated refresh.

```sh
spec-check QCP_examples/LLM_bench/NOIP --scope translation-unit -IQCP_examples/verification/ -IQCP_examples/stdlib/ -IQCP_examples/ --json noip-spec.json
python -m pytest -q scripts/tests/test_definition_outputs.py scripts/tests/test_refresh_rocq_candidates.py scripts/tests/test_rocq_collections.py
```

To compare fresh outputs with the checked-in files, set `QCP_BIN_DIR` to the
directory containing matching builds of `symexec` and `StrategyCheck`. Choose
a new audit directory for every run.

```sh
python scripts/refresh_rocq_candidates.py --collection LLM_bench/NOIP --audit-root noip-audit -j 4
```

Review `changed`, `new` and `shared_variants` in `noip-audit/summary.json`.
The command reports differences without updating the source tree. Keep the
checked-in automatic and manual proofs when updating goals. Avoid `--publish`
because generated automatic templates can replace completed proofs with
`Admitted`. Run the Dune build above to type-check the proofs against the
current goals. An `Abort` command discards an attempted proof.

## Additional verified examples

- 2009: P1071, P1072, P1074
- 2011: P1003, P1311
- 2013: P1966, P1969
- 2015: P2668
- 2017: P3951, P3952
- 2021: P7960, P7961
- 2023: P9868, P9869, P9870
- 2025: P14635, P14636

## Cao Shuyuan archive import

`caoshuyuan-import.json` records the original paths and SHA-256 hashes for
all 374 files from `曹书源NOIP.rar` (53 cases). C entry points use the problem
ID as their filename; Rocq file stems are preserved and their imports use
the corresponding `SimpleC.EE.LLM_bench.NOIP.y<year>.<problem>` namespace.

The import covers 2008, 2010, 2012, 2014, 2016, 2018, 2020, 2022, 2024,
and 2026, retaining the archive's year labels. Alternative implementations
of P2822, P5019, and P5020 live under each problem's `caoshuyuan/` directory
in both trees, preserving the existing sources and proofs.

The original archive had the following packaging issues:

- P2118 (Ratio) and P2239 (Spiral) contain unrelated problem statements.
  Their original statements are retained as `archive_problem.md`; the
  corrected `problem.md` files identify the actual problem and source.
- P7116 (WeChatSteps) imports `walk_lib.v`, which was absent from the
  original archive. The supplementary archive now supplies this dependency.

Importing proof files does not establish that their obligations are complete
or compatible with the current toolchain. See `import-validation.md` for
the checks performed after merging main.
See [the missing-dependency checklist](missing-dependencies.md) for files
and the remaining validation scope. The supplementary archive
`曹书源NOIP(1).rar` supplies `walk_lib.v` and corrects both statements; all
other 372 files are identical. All three corrections were imported on
2026-12-11. The new library only adapts standard-library imports from `Coq`
to `Stdlib`; its mathematical definitions are preserved.
P7116 has also been regenerated and its manual proofs refreshed. The final
Dune goal-check build passed for all 53 imported cases; the remaining
generated proof placeholders are documented in `import-validation.md`.
