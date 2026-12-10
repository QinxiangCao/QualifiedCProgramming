# Common: C Types and Operations

Imports: `SimpleC_Common.CTypes`, `SimpleC_Common.COps`, and
`SimpleC_Common.Notations`.

Corresponds to `Rocq/Common/{CTypes,COps,Notations}.v`. Provides type tags,
equality tests, integer bounds, and local option notation. Depends only on HOL
and standard libraries. Equality decisions retain their result; correctness
theorems replace the source proof payload.

## Build

From the QCP repository root:

```powershell
.\scripts\build-isabelle.ps1 -Session SimpleC_Common_Tests
```

```sh
sh scripts/build-isabelle.sh build SimpleC_Common_Tests
```

Use `SimpleC_Common` to build only the library.
