# Standard-Library String Interface

`Stdlib_StringLib.thy` corresponds to `Rocq/stdlib/string_lib.v`.
It supplies definitions and theorems for cases and strategies, not C library
execution semantics.

- Strings are integer lists. `all_ascii` requires values from 0 to 127;
  `no_inner_nul` excludes zero in the body.
- `valid_string` combines those predicates; `c_string` appends a terminating zero.
- `store_string full p s` calls `full p (string_length s + 1) (c_string s)`
  without adding `valid_string`. The separation-logic library's similarly named
  predicate has different conditions.
- `memmove_content` reads from the original list, including overlapping copies.

Bind the actual character-array operation. `string_strategy.tsv` maps the source
symbol to `Stdlib_StringLib.store_string CharArray.full`.
Do not replace integer strings with Unicode text or automatic byte truncation.

This directory has no global session registration. Cases and strategies register
and load the required files in their own sessions. Library theorems require full
proofs even when generated case templates contain `sorry`.

See [Codeforces support](../examples/LLM_bench/Codeforces/README.md) for arrays
and sums.
