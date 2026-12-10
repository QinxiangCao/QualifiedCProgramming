# FP: Orders and Fixed Points

| Import | Contents |
| --- | --- |
| `FP.FP_Coqlib` | Supporting interfaces |
| `FP.LiftConstructors` | Lifted constructions |
| `FP.PartialOrder_Setoid` | Orders and bounds over an equivalence relation |
| `FP.KnasterTarski` | Knaster–Tarski fixed points |
| `FP.BourbakiWitt` | Natural-number iteration and countable suprema |
| `FP.AllFramework` | Interface combinations |
| `FP.SetsFixedpoints` | Set-interface fixed points |

`Order`, `Equiv`, `OmegaLub`, `Bot`, `Lub`, and `Glb` are dictionary values.
Select operations and laws in the appropriate context. Ordinary and reverse
orders, set instances, and function lifts remain distinct. A general equivalence
is not replaced by HOL equality.

`KT_fix_l`, `KT_fix_g`, `glb_of_lub`, and `BW_fix` retain source definitions.
HOL `lfp/gfp` are used through proved correspondences. `SSeq_Continuous_Operations`
keeps input/output set operations separate without adding output-side laws.

`order_scope` supplies explicit-instance notation. Pass needed facts to methods,
for example `using H by (BourbakiWitt.solve_order "order_rel RA")`.
This proof fragment assumes `H` and `RA` are already in context.

Depends on SetsClass. Supporting correspondence proofs are in `Support/`.

## Build

From the QCP repository root:

```powershell
.\scripts\build-isabelle.ps1 -Session FP_Tests
```

```sh
sh scripts/build-isabelle.sh build FP_Tests
```

Use `FP` to build only the library.
