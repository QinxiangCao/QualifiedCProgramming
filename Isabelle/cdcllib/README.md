# CDCLLib

| Import | Contents |
| --- | --- |
| `CDCLLib.sat_shared_lib` | Literals, clauses, CNF, assignments, satisfaction, counts, and unit clauses |
| `CDCLLib.cdcl_shared_lib` | CDCL states, decision levels, reasons, learned clauses, and watched-literal invariants |

The corresponding source files are in `Rocq/examples/Applications_human/cdcllib/`. `literal` retains
`Pos/Neg` with integer variables; clauses and CNFs are lists. Decision interfaces
retain Boolean results and correctness properties, not proof payloads.

Depends only on ListLib. C MiniSat programs, VCs, and storage predicates are
separate. Permutation support is in `Support/SAT_Permutation.thy`; there is no
additional global syntax or dedicated automation.

## Build

From the QCP repository root:

```powershell
.\scripts\build-isabelle.ps1 -Session CDCLLib_Tests
```

```sh
sh scripts/build-isabelle.sh build CDCLLib_Tests
```

Use `CDCLLib` to build only the library.
