# TraceLib

Covers 21 active source files for traces, recursion, loops, and ghost state.

| Import | Contents |
| --- | --- |
| `TraceLib.Trace_MapLib` | Maps with explicit equality decisions |
| `TraceLib.GhostCode`, `TraceLib.GhostCodeErr` | Ghost state with normal/error programs |
| `TraceLib.TraceBasic`, `TraceLib.TraceLogic` | Lists, positions, and past-time properties |
| `TraceLib.TraceRecur`, `TraceLib.TraceLoop` | Recursive and loop traces |
| `TraceLib.TraceLib`, `TraceLib.TraceLibErr` | Branch aggregates |

`Trace_MapLib` avoids a theory-name collision. Normal state relations and
MonadErr results remain separate; error-branch `Gequiv` constrains both outcomes.

`TraceLogic` concerns finite-list prefixes, not future-time LTL on infinite
traces. Position subtraction is natural subtraction; `lift` at zero reads the
first item. `before` excludes earlier occurrences of its second predicate;
`before_eq` also excludes the current position.

`StatementTrace` retains its label-map data. `SnapshotBodySafe` describes whole-body
safety, including error behavior, not termination. Ordinary and trace-program
instances are independently selected. HOL state types are nonempty; trace lists
may be empty.

Dependencies are listed in [ROOT](ROOT). `Support/` contains proof infrastructure.

## Build

From the QCP repository root:

```powershell
.\scripts\build-isabelle.ps1 -Session TraceLib_Tests
```

```sh
sh scripts/build-isabelle.sh build TraceLib_Tests
```

Use `TraceLib` to build only the library.
