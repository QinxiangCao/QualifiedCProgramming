# Insertion Sort

The `QCP_insertion_sort` session contains the case library, generated goals,
proofs, helpers, and contract assembly. It is not in global ROOTS.

- `insertion_sort_lib.thy` provides the source algorithm definitions and library theorems.
- Manual proofs cover primary obligations and return splits.
- Auto retains generated obligations with `sorry` and external trust.
- The check assembles primary proofs using the case's `named_theorems` collection.

Witnesses use `abbreviation` and need no witness `_def` unfolding. The controller
archives generation metadata after successful final checking; ordinary builds
use the theories and ROOT. For an independent package recheck, provide
`--input-source QCP_examples/LLM_bench/Algorithms/insertion_sort/insertion_sort.c`
and the generation include paths. Regenerating into a new directory does not
copy completed manual proofs automatically.

See [Quick start](../../../../docs/QUICKSTART.md) and
[Validation](../../../../docs/VALIDATION.md). Completed manual proofs are not
complete kernel verification while auto placeholders remain.
