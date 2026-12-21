# Verified libc implementation examples

This directory contains the QCP standard-library contracts (`string.h`,
`stdlib.h` and `string.strategies`) and implementation case studies under `musl/` and
`glibc/`. The implementation contracts do **not** replace the generic contracts:
the machine models, integer prototypes and memory preconditions differ.

## Public headers and specification provenance

Every published function contract must come from an implementation checked in
this repository. Reuse its exact signature, preconditions and postconditions;
do not generalize ASCII bytes, bounds, pointer widths or overlap guarantees
without a corresponding verification. The implementations below consume the
public headers with `/*@ default */`, so there is one source of each contract.

| Header / functions | Implementation under `QCP_examples/` | Rocq interface under `Rocq/examples/` |
| --- | --- | --- |
| `string.h`: `strlen` | `LLM_bench/Engineering/string/strlen.c` | `LLM_bench/Engineering/string/strlen_goal_check.v` |
| `string.h`: `memcpy`, `memmove`, `memset` | `LLM_bench/Engineering/string/memory.c` | `LLM_bench/Engineering/string/memory_goal_check.v` |
| `string.h`: `memchr`, `strchr` | `LLM_bench/Engineering/string/search.c` | `LLM_bench/Engineering/string/search_goal_check.v` |
| `string.h`: `strcmp`, `strncmp` | `LLM_bench/Engineering/string/strcmp.c` | `LLM_bench/Engineering/string/strcmp_goal_check.v` |
| `string.h`: `strcpy`, `strncpy` | `LLM_bench/Engineering/string/strcpy.c` | `LLM_bench/Engineering/string/strcpy_goal_check.v` |
| `string.h`: `strcat`, `strncat` | `LLM_bench/Engineering/string/strcat.c` | `LLM_bench/Engineering/string/strcat_goal_check.v` |
| `stdlib.h`: `abs` | `QCP_demos_human/simple_arith/abs.c` (also `QCP_demos_LLM`) | `QCP_demos_human/simple_arith/abs_goal_check.v` |

These interfaces check the manual functional proofs. Their generated automatic
safety obligations currently use `Admitted`, following QCP's trusted automatic
solver workflow; they are **not** entirely closed Rocq proofs. A successful
Rocq build alone does not discharge those assumptions. The table records the
existing verification scope, and does not claim that every backend has proved
every contract. `memchr.c` is an additional verification of the same header spec.

The generic string API retains QCP's `int` lengths and ASCII restrictions.
`strcmp`/`strncmp` retain the exact byte-difference result proved for these
implementations. `abs` excludes `INT_MIN`. `stddef.h` keeps QCP's existing
`unsigned int` model of `size_t`; it is not the host ABI's definition.
No `math.h` is published yet: the repository has no matching verified floating
point library function contracts to export. Integer `abs` belongs to `stdlib.h`.

New examples use `Extern`. `Extern Coq`, `Extern Lean` and `Extern Isabelle`
remain accepted aliases of the same logical declaration; select imports and
printed names with the backend-specific `Import` and `Printing` annotations.

## Implementation-specific contracts

| Case | Implementation / public specification | Formal interface | Scope |
| --- | --- | --- | --- |
| musl strstr | [musl/strstr_RL.c](musl/strstr_RL.c) | `musl/strstr_rel_goal_check.v` | Full adapted dispatcher, short needles and Two-Way; first match or NULL; separated input strings |
| glibc strstr | [glibc/strstr_RL.c](glibc/strstr_RL.c) | `glibc/strstr_goal_check.v` and dynamic search components | Dispatcher, short needles, dynamic Horspool and Two-Way; first match or NULL |
| glibc word strlen | [glibc/strlen_word_spec.h](glibc/strlen_word_spec.h) | `glibc/strlen_word_goal_check.v` | Capacity and exact-size object contracts; actual eight-byte loads |
| glibc byte memmove | [glibc/memmove_spec.h](glibc/memmove_spec.h) | `glibc/memmove_goal_check.v` plus byte/loop interfaces | Separated, left/right overlap, same range and empty copy |

All formal paths in the table are relative to
[`Rocq/examples/stdlib`](../../Rocq/examples/stdlib).
These adapted cases establish safety and partial correctness under their own
machine models and contracts, not unconditional verification of original libc.
Some generated strstr automatic proofs contain `Admitted`; external calls retain
their specified contracts. Word strlen and byte memmove have Rocq proofs for
all checked interface obligations. Word strlen requires initialized, eight-byte
aligned object capacity sufficient for its loads, not whole-page accessibility;
original SWAR formulas are not covered. Memmove excludes word/page/memcpy paths.

## Reproduce

Run from the repository root with the QCP-recommended Coq/Rocq and Dune toolchain
on PATH:

```sh
python3 QCP_examples/stdlib/tools/verify.py
```

The script regenerates all 12 translation-unit goals into `.tmp/stdlib-verification`, requires byte-for-byte
equality with the checked-in goals, then builds the complete Rocq interfaces
and assumption audits. It never replaces the formal proof files.

Original libc snapshots are not bundled. To additionally check the glibc source
adaptations, supply a glibc 2.40 source tree with `--glibc-source /path/to/glibc-2.40`.
Without this option, source correspondence checks are explicitly skipped.

Use `--symexec /path/to/symexec` and `--dune /path/to/dune` for explicit tools.
`--generate-only` and `--build-only` run the two phases separately.
Select the intended opam switch before running the script (or use
`opam exec --switch=<switch> -- python3 QCP_examples/stdlib/tools/verify.py`);
`--dune` alone does not select the Coq/Rocq compiler.
Use `--case glibc/strlen_word` (repeatable) to select individual units. Outputs and
logs stay under `.tmp`; compiled `.vo`/`.glob` files are not contribution sources.

The fixed-length Two-Way/Horspool cases are retained as proof dependencies and
independent regression targets. Historical duplicates, controller attempts,
editor probes and the separate contest problem are not part of this submission.
