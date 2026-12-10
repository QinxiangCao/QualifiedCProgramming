# SumLib: Finite Integer Sums

Import `SumLib.SumLib`, or select a component:

| Theory | Contents |
| --- | --- |
| `Sum` | Enumeration, sums, and basic properties |
| `ZRange` | Half-open integer ranges |
| `ZRect` | Rectangular enumeration and sum interchange |
| `ListMember` | Sums over distinct list members |
| `FiniteExtra` | Subsets, products, fixed-length lists, and powersets |
| `GraphSum` | Source import-only interface; no GraphLib dependency |

Enumerations are lists. `Finite_Operations enum` fixes the data;
`Finite P enum` requires exact, duplicate-free coverage. Different valid
enumeration orders remain selectable. Locally use `sum P f`; externally use
`Finite_Operations.sum enum P f`. Computation is a right fold with zero.

`Zrange` is half-open; reversed ranges are empty. `Zrect` iterates x outside y.
`finite_list_member` keeps last-occurrence order, counting duplicates once.
`sublists` follows `rev (subseqs xs)`. Negative lengths enumerate no lists;
length zero includes the empty list even for an empty alphabet.
Powersets enumerate predicates, not finite labels or function ranges.

The optional `sumlib_range_syntax` bundle provides `ZSUM` over the source range
enumeration. It is distinct from HOL's set sum `∑`.

Depends on AUXLib and its dependencies; no additional AFP package is required.

## Build

From the QCP repository root:

```powershell
.\scripts\build-isabelle.ps1 -Session SumLib_Tests
```

```sh
sh scripts/build-isabelle.sh build SumLib_Tests
```

Use `SumLib` to build only the library.
