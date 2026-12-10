# MaxMinLib

Import `MaxMinLib.MaxMin` for general definitions and
`MaxMinLib.MaxMin_Interface` for integer, natural, and option instances.
Corresponds to `Rocq/MaxMinLib/{MaxMin,Interface}.v`.

`TotalOrder le` requires reflexivity, transitivity, antisymmetry, and totality.
Its `standard` sublocale reuses HOL `linorder` without imposing a canonical
type-class order. Different relations on one type remain possible.

`MaxMin.le_max/le_min` use `ord.max/ord.min`. The six extrema predicates retain
separate object/value types, predicate-set arguments, and default branches;
they do not assume finiteness or nonemptiness.

`Z_le_total`, `Nat_le_total`, `Nat_op_le_total`, and `Z_op_le_total` are
totality theorems, not decision algorithms. Source branch data is not retained:
antisymmetry makes either equality branch yield the same extremum here.
Option `None` is positive infinity and absorbs addition.

Local bundles: `maxmin_syntax`, `maxmin_predicate_syntax`, and
`proper_relation_syntax`. The six congruence facts are in `maxmin_proper`.
Binder, pair, and nested tuple forms are supported; arbitrary constructor
patterns are not a general syntax interface.

Depends on SetsClass. See [Notation](../docs/NOTATION.md).

## Build

From the QCP repository root:

```powershell
.\scripts\build-isabelle.ps1 -Session MaxMinLib_Tests
```

```sh
sh scripts/build-isabelle.sh build MaxMinLib_Tests
```

Use `MaxMinLib` to build only the library.
