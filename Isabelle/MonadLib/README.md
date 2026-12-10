# MonadLib

Import `MonadLib.MonadLib` or one of the independent branches:

| Import | Representation |
| --- | --- |
| `MonadLib.StateRelMonad` | Initial state, result, and final state relation |
| `MonadLib.StateRelMonadErr` | Separate normal and error state relations |
| `MonadLib.OptionMonad` | Optional result |
| `MonadLib.ListMonad` | Ordered results with multiplicity |
| `MonadLib.SetMonad` | Predicate-set results |

Covers 21 selected core files and the library's mergesort and kmp examples.
Source `fme_rel`, `union_find_err`, and other tests are not included.
The core parent is FP; library examples also use ListLib.

Use `Rec`, `increasing`, `mono`, `continuous`, and `mono_cont` in their
operation contexts. Fixed-point properties require the corresponding laws.
State, result, and operation instances remain separate; Hoare parameters stay
explicit. HOL state types are nonempty.

Notation and methods are instance-specific; Isar facts do not support arbitrary
Ltac-style in-place mutation. `SetFixpointLib` distinguishes the Set branch from
StateRel's `FixpointLib`.

Library algorithm examples use `MonadLib_Examples` and
`MonadLib_Examples_Tests`; they are relational proofs, not generated C VCs.
See [Notation](../docs/NOTATION.md).

## Build

From the QCP repository root:

```powershell
.\scripts\build-isabelle.ps1 -Session MonadLib_Tests
```

```sh
sh scripts/build-isabelle.sh build MonadLib_Tests
```

Use `MonadLib` to build only the library.
