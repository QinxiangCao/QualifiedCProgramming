# Selection-Sort Library

`optimized_selection_sort_lib.thy` preserves three active source declarations.
Both optimized_selection_sort and selection_sort use it. Extrema use MaxMinLib;
permutation uses multiset equality and preserves duplicates.

Each generated case loads its own library copy. `Tests/Selection_Library_Test.thy` covers empty lists,
duplicates, negative values, multiplicity, and interface premises.

Library proofs do not establish either C case's completion. Check each package
using [Validation](../../../../docs/VALIDATION.md).
