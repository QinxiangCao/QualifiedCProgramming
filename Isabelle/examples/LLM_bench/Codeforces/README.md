# Shared Codeforces Libraries

| Source | Theory | Purpose |
| --- | --- | --- |
| `array2_ext_lib.v` | `Array2_ExtLib.thy` | Pure 2D list operations and storage-view conversion |
| `SpecHelpers.v` | `SpecHelpers.thy` | Cardinality, integer/real sums, and local `# P` notation |

Source files are in `Rocq/examples/LLM_bench/Codeforces/`. These shared libraries
are separate from case-specific `_lib` files and are loaded explicitly by each
consumer; the directory is not registered in global ROOTS.

## Arrays

`Array2` preserves pure operations and update laws. `mixed_val None = 0` does
not establish initialization; reads still require `mixed_def`.
`Array2Convert` binds the actual `Array2LibSig` instance. Integer and character
cell sizes, row strides, and instances remain separate.

Source lemma `Array2.mixed_cell_def` keeps its name; the definition's unfolding
fact is `Array2.mixed_cell_definition`.

## Sums and cardinality

`SpecHelpers` uses SumLib enumeration data and `Finite` certificates.
`set_card` and `sum_set_R` are defined in `Finite_Operations`; validity properties
require the corresponding `Finite` context. Local `# P` selects that enumeration.

Integer and real `sum_range` include the right endpoint; empty ranges sum to zero.
Real sums follow the source right fold.

`SpecHelpers_Test.thy` provides functional tests. See also
[standard-library strings](../../../stdlib/README.md).
