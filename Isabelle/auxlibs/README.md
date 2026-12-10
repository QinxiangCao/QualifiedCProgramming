# AUXLib

Import `AUXLib.<theory>` as needed. Covers eleven selected source files, including
`MonotonicList.v`; source `Bool.v`, `Tactics.v`, and `Vec.v` are not included.

| Interface | Purpose |
| --- | --- |
| `EqDec` | Explicit `eq_decision` data and correctness |
| `ListLib`, `VMap` | Membership, lists, and map updates |
| `BinaryTree` | Abstract trees, search, insertion, and deletion |
| `OrdersDecFact` | Explicit orders and comparisons |
| `relations` | Bounds, monotonicity, continuity, and fixed points |
| `MonotonicList` | Strict/non-strict increasing/decreasing index predicates |
| `int_auto` | Methods for registered CompCert integer forms |

Equality decisions, defaults, and update order stay explicit. BinaryTree is not
fixed to HOL Tree or a canonical order; `Support/BinaryTree_Model.thy` is a concrete
model. Recursors are provided per result type. Fin, Vector, and soft-family
guards remain required.

`Support/AUX_Arithmetic.thy` provides arithmetic lemmas;
`Support/AUX_NumberTheory.thy` provides selected Bézout, gcd, lcm, prime,
coprimality, and parity interfaces. `Zis_gcd` permits negative gcd witnesses;
HOL `gcd` chooses a nonnegative result. `prime_eq_native` and `lcm_eq_native`
provide the corresponding standard-library bridges. `Z.rem` remains truncating.

`int_auto_H` splits conjunctions left-to-right and simplifies registered forms;
it may make no change when none apply.

Depends on FP, SetsClass, CompCert_Lib, ListLib, and Common. See
[representation conditions](../docs/REPRESENTATION_CONDITIONS.md).

## Build

From the QCP repository root:

```powershell
.\scripts\build-isabelle.ps1 -Session AUXLib_Tests
```

```sh
sh scripts/build-isabelle.sh build AUXLib_Tests
```

Use `AUXLib` to build only the library.
