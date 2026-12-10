# Abstract Algorithm Models

Provides the following six algorithm files used by Rocq examples.

| Import | Contents |
| --- | --- |
| `Algorithms.Algorithm_MapLib` | Maps and explicit equality decisions |
| `Algorithms.Floyd` | In-place distance updates and triple iteration |
| `Algorithms.Dijkstra` | Distances, visited sets, relaxation, and invariants |
| `Algorithms.DFS` | Visited sets, recursion, and traces |
| `Algorithms.Prim` | Spanning-tree edge selection and loop variants |
| `Algorithms.Kruskal` | Initial forests, edge selection, and correctness |

The parent is TraceLib, with an explicit GraphLib dependency.
`Algorithm_MapLib` avoids a theory-name collision.

Models preserve nondeterministic choice and partial correctness; safety does
not imply termination. Floyd and Dijkstra do not add a finite-graph assumption.
Prim and Kruskal retain their respective laws; Prim2's bounded iteration uses
`FiniteGraph`.

Pure graph-property theories are in `GraphLib/examples/`; C-program VCs are in
the case directories. This session covers the six models listed above.

## Build

From the QCP repository root:

```powershell
.\scripts\build-isabelle.ps1 -Session Algorithms_Tests
```

```sh
sh scripts/build-isabelle.sh build Algorithms_Tests
```

Use `Algorithms` to build only the library.
