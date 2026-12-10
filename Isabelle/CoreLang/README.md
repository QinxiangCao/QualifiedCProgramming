# Core C Types

`SimpleC_SL.CoreCTypes` corresponds to `Rocq/CoreLang/CTypes.v` and belongs
to the `SimpleC_SL` session.

Provides recursive C types, declarations, definitions, equality decisions, and
induction rules. Function signatures preserve pointee types, argument lists,
optional array lengths, and named types. `SimpleCtypeNotations` supplies local
notation.

`SimpleCtype` and CNotation's `front_end_type` serve different interfaces.
They are not interchangeable. Equality decisions retain Boolean results and
correctness theorems, not source proof-object computation.

## Build

From the QCP repository root:

```powershell
.\scripts\build-isabelle.ps1 -Session SimpleC_SL_Tests
```

```sh
sh scripts/build-isabelle.sh build SimpleC_SL_Tests
```

Use `SimpleC_SL` to build only the library.
