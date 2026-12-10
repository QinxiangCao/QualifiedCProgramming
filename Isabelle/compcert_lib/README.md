# CompCert Integer Support

Imports: `CompCert_Lib.Coqlib`, `CompCert_Lib.Zbits`, and
`CompCert_Lib.Integers`.

- Source `positive` uses HOL `num`; `xH/xO/xI` correspond to `One/Bit0/Bit1`.
- Source `Z` uses `int`. `zquot/zrem` truncate toward zero, unlike HOL `div/mod`.
- `Make.int` is a transparent Word alias. `Make.mkint`, `Make.intval`, and
  `Make.intrange` provide construction, projection, and validity.
- The `Make` locale requires `LENGTH('w) = wordsize`. `Int`, `Byte`, and `Int64`
  select the appropriate instances.
- `Zbits.EQ_MODULO` properties require a positive modulus only where needed;
  cross-modulus theorems keep both instances.

Methods `inv`, `predSpec`, `decEq`, `exploit`, and `extlia` support registered
proof patterns, not arbitrary Ltac programs. `inv` uses registered case rules,
constructors, and equality facts.

The build requires pinned AFP Word_Lib. See
[representation conditions](../docs/REPRESENTATION_CONDITIONS.md).

## Build

From the QCP repository root:

```powershell
.\scripts\build-isabelle.ps1 -Session CompCert_Lib_Tests
```

```sh
sh scripts/build-isabelle.sh build CompCert_Lib_Tests
```

Use `CompCert_Lib` to build only the library.
