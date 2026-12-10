# GraphLib

Covers the 21 active files in `Rocq/GraphLib/`, including five algorithm-property
files. Source-excluded `directed/dfstree_dfn.v` and `undirected/bigraph.v` are
not included. C programs and graph storage predicates are separate.

| Import | Contents |
| --- | --- |
| `GraphLib.GraphLib` | Basic aggregate |
| `GraphLib.graph_basic`, `GraphLib.path` | Abstract graphs and paths |
| `GraphLib.reachable_basic`, `GraphLib.reachable_restricted` | Reachability |
| `GraphLib.tree`, `GraphLib.rootedtree`, `GraphLib.dfstree` | Trees and DFS |
| `GraphLib.floyd`, `GraphLib.dijkstra` | Shortest-path properties |
| `GraphLib.prim`, `GraphLib.kruskal`, `GraphLib.tarjan` | MST and SCC properties |
| `GraphLib.Graph_AFP` | Conditional AFP correspondence |

The aggregate does not import every independent branch. `Graph_Syntax`
corresponds to source `Syntax.v`.

Graph/path data and instances remain explicit. FiniteGraph's raw enumeration
covers valid objects but need not be exact or duplicate-free. Path recursion
preserves decomposition data and valid result fibers per HOL result type.

AFP correspondence applies only under its proved conditions. Source zero-step
reachability permits self-reachability at invalid vertices; corresponding AFP
statements need explicit endpoint conditions. `destruct_equality` supports
registered equality-substitution patterns.

Depends on MaxMinLib, ListLib, and pinned AFP Graph_Theory. See
[representation conditions](../docs/REPRESENTATION_CONDITIONS.md).

## Build

From the QCP repository root:

```powershell
.\scripts\build-isabelle.ps1 -Session GraphLib_Tests
```

```sh
sh scripts/build-isabelle.sh build GraphLib_Tests
```

Use `GraphLib` to build only the library.
