From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
From SimpleC.Verification Require Import SafeExecPrelude.
Require Import Algorithms.DFS.DFS.
Require Import SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_lib.
Import ZSimpleGraph.
Local Open Scope sac.
From SimpleC.Verification Require Import safeexec_strategy_goal.
From SimpleC.Verification Require Import safeexec_strategy_proof.
From SimpleC.Verification Require Import int_ptr_array2_strategy_goal.
From SimpleC.Verification Require Import int_ptr_array2_strategy_proof.

Module Specs.
Module dfs_adjacency_matrix_2Darray.
Definition low_level_spec : naive_C_Rules.Spec ([ *  * i32; i32;  * i32; i32], void)%ctype :=
  fun F =>
ALL (g: G),
ALL (rows: (@list (@list Z))),
ALL (visited_set: (Z -> Prop)),
ALL (X: (unit -> ((Z -> Prop) -> Prop))),
HoareFun ([ *  * i32; i32;  * i32; i32], void)%ctype
  (fun '((_ as matrix), ((_ as vertex_count_2), ((_ as visited_2), (_ as vertex)))) =>
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set)) (DFSAdjacencyMatrix2Darray.dfs_program (g) (vertex)) X ) ”
  &&  (DFSAdjacencyMatrix2Darray.store_graph matrix g rows )
  **  (DFSAdjacencyMatrix2Darray.visited visited_2 g visited_set )))
  (fun '((_ as matrix), ((_ as vertex_count_2), ((_ as visited_2), (_ as vertex)))) (_ : unit) =>
  (EX (low_visited_set: (Z -> Prop)) ,
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set low_visited_set ) ”
  &&  “ (low_visited_set vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (low_visited_set)) ((@Monad.ret ( StateRelMonad.M  (Z -> Prop)) _ unit) (tt)) X ) ”
  &&  (DFSAdjacencyMatrix2Darray.store_graph matrix g rows )
  **  (DFSAdjacencyMatrix2Darray.visited visited_2 g low_visited_set )))
  F.
Definition bind_spec : naive_C_Rules.Spec ([ *  * i32; i32;  * i32; i32], void)%ctype :=
  fun F =>
ALL B : Type,
ALL (g: G),
ALL (rows: (@list (@list Z))),
ALL (visited_set: (Z -> Prop)),
ALL (c: (unit -> (@ StateRelMonad.M  (Z -> Prop) B))),
ALL (X: (B -> ((Z -> Prop) -> Prop))),
HoareFun ([ *  * i32; i32;  * i32; i32], void)%ctype
  (fun '((_ as matrix), ((_ as vertex_count_2), ((_ as visited_2), (_ as vertex)))) =>
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) B) ((@eq (Z -> Prop)) (visited_set)) ((@Monad.bind ( StateRelMonad.M  (Z -> Prop)) _ unit B) ((DFSAdjacencyMatrix2Darray.dfs_program (g) (vertex))) (c)) X ) ”
  &&  (DFSAdjacencyMatrix2Darray.store_graph matrix g rows )
  **  (DFSAdjacencyMatrix2Darray.visited visited_2 g visited_set )))
  (fun '((_ as matrix), ((_ as vertex_count_2), ((_ as visited_2), (_ as vertex)))) (_ : unit) =>
  (EX (bind_visited_set: (Z -> Prop)) ,
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set bind_visited_set ) ”
  &&  “ (bind_visited_set vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) B) ((@eq (Z -> Prop)) (bind_visited_set)) ((@applyf unit (@ StateRelMonad.M  (Z -> Prop) B)) (c) (tt)) X ) ”
  &&  (DFSAdjacencyMatrix2Darray.store_graph matrix g rows )
  **  (DFSAdjacencyMatrix2Darray.visited visited_2 g bind_visited_set )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([ *  * i32; i32;  * i32; i32], void)%ctype :=
  fun F =>
ALL (g: G),
ALL (initial_visited_set: (Z -> Prop)),
HoareFun ([ *  * i32; i32;  * i32; i32], void)%ctype
  (fun '((_ as matrix), ((_ as vertex_count_2), ((_ as visited_2), (_ as vertex)))) =>
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (DFSAdjacencyMatrix2Darray.empty_visited initial_visited_set ) ”
  &&  (DFSAdjacencyMatrix2Darray.graph matrix g )
  **  (DFSAdjacencyMatrix2Darray.visited visited_2 g initial_visited_set )))
  (fun '((_ as matrix), ((_ as vertex_count_2), ((_ as visited_2), (_ as vertex)))) (_ : unit) =>
  (EX (high_visited_set: (Z -> Prop)) ,
  “ forall (v : Z), ((high_visited_set v ) -> (DFSAdjacencyMatrix2Darray.graph_reachable g vertex v )) ”
  &&  “ forall (v : Z), ((DFSAdjacencyMatrix2Darray.graph_reachable g vertex v ) -> (high_visited_set v )) ”
  &&  (DFSAdjacencyMatrix2Darray.graph matrix g )
  **  (DFSAdjacencyMatrix2Darray.visited visited_2 g high_visited_set )))
  F.
End dfs_adjacency_matrix_2Darray.
End Specs.

Module FnPtrSpec.
Module dfs_adjacency_matrix_2Darray.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "dfs_adjacency_matrix_2Darray" ) ) Specs.dfs_adjacency_matrix_2Darray.low_level_spec.
Definition bind_spec : Assertion :=
  func_ptr_spec ( &( "dfs_adjacency_matrix_2Darray" ) ) Specs.dfs_adjacency_matrix_2Darray.bind_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "dfs_adjacency_matrix_2Darray" ) ) Specs.dfs_adjacency_matrix_2Darray.high_level_spec.
End dfs_adjacency_matrix_2Darray.
End FnPtrSpec.

(*----- Function dfs_adjacency_matrix_2Darray -----*)

Definition dfs_adjacency_matrix_2Darray_safety_wit_1 :=
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (values: (@list Z))  (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : (0 < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (0 <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : (ZSimpleGraph.vertex_valid g vertex )) (PreH7 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set)) (DFSAdjacencyMatrix2Darray.dfs_program (g) (vertex)) X )) (PreH8 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows )) (PreH9 : (((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) = vertex_count_2)) (PreH10 : (ZSimpleGraph.visited_values g values visited_set )),
  ((( &( "matrix" ) )) # Ptr  |-> matrix)
  **  ((( &( "visited" ) )) # Ptr  |-> visited_2)
  **  ((( &( "vertex_count" ) )) # Int  |-> vertex_count_2)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  (IntPtrArray2.full matrix vertex_count_2 rows )
  **  (IntArray.full visited_2 vertex_count_2 values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition dfs_adjacency_matrix_2Darray_safety_wit_2 :=
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (values: (@list Z))  (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : (0 < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (0 <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : (ZSimpleGraph.vertex_valid g vertex )) (PreH7 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set)) (DFSAdjacencyMatrix2Darray.dfs_program (g) (vertex)) X )) (PreH8 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows )) (PreH9 : (((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) = vertex_count_2)) (PreH10 : (ZSimpleGraph.visited_values g values visited_set )),
  ((( &( "neighbor" ) )) # Int  |->_)
  **  (IntArray.full visited_2 vertex_count_2 ((@replace_Znth Z) (vertex) (1) (values)) )
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix)
  **  ((( &( "visited" ) )) # Ptr  |-> visited_2)
  **  ((( &( "vertex_count" ) )) # Int  |-> vertex_count_2)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  (IntPtrArray2.full matrix vertex_count_2 rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dfs_adjacency_matrix_2Darray_safety_wit_3 :=
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (scan_visited_set2: (Z -> Prop)) (scan_values2: (@list Z)) (neighbor: Z) (edge_exists: Z)  (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : (0 < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (0 <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : (0 <= neighbor)) (PreH7 : (neighbor < vertex_count_2)) (PreH8 : (edge_exists = ((@Znth Z) (neighbor) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z)))) (0)))) (PreH9 : (ZSimpleGraph.vertex_valid g vertex )) (PreH10 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor scan_visited_set2 )) (PreH11 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set scan_visited_set2 )) (PreH12 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (scan_visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X )) (PreH13 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows )) (PreH14 : (ZSimpleGraph.visited_values g scan_values2 scan_visited_set2 )) (PreH15 : (((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) = vertex_count_2)),
  ((( &( "matrix" ) )) # Ptr  |-> matrix)
  **  ((( &( "visited" ) )) # Ptr  |-> visited_2)
  **  ((( &( "vertex_count" ) )) # Int  |-> vertex_count_2)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "neighbor" ) )) # Int  |-> neighbor)
  **  ((( &( "edge_exists" ) )) # Int  |-> edge_exists)
  **  (IntPtrArray2.full matrix vertex_count_2 rows )
  **  (IntArray.full visited_2 vertex_count_2 scan_values2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dfs_adjacency_matrix_2Darray_safety_wit_4 :=
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (scan_visited_set2: (Z -> Prop)) (scan_values2: (@list Z)) (neighbor: Z) (edge_exists: Z)  (PreH1 : (edge_exists <> 0)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : (0 < vertex_count_2)) (PreH4 : (vertex_count_2 < INT_MAX)) (PreH5 : (0 <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (0 <= neighbor)) (PreH8 : (neighbor < vertex_count_2)) (PreH9 : (edge_exists = ((@Znth Z) (neighbor) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z)))) (0)))) (PreH10 : (ZSimpleGraph.vertex_valid g vertex )) (PreH11 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor scan_visited_set2 )) (PreH12 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set scan_visited_set2 )) (PreH13 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (scan_visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X )) (PreH14 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows )) (PreH15 : (ZSimpleGraph.visited_values g scan_values2 scan_visited_set2 )) (PreH16 : (((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) = vertex_count_2)),
  (IntArray.full visited_2 vertex_count_2 scan_values2 )
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix)
  **  ((( &( "visited" ) )) # Ptr  |-> visited_2)
  **  ((( &( "vertex_count" ) )) # Int  |-> vertex_count_2)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "neighbor" ) )) # Int  |-> neighbor)
  **  ((( &( "edge_exists" ) )) # Int  |-> edge_exists)
  **  (IntPtrArray2.full matrix vertex_count_2 rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dfs_adjacency_matrix_2Darray_safety_wit_5 :=
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (visited_set2: (Z -> Prop)) (values2: (@list Z)) (neighbor: Z) (edge_exists: Z)  (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : (0 < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (0 <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : (0 <= neighbor)) (PreH7 : (neighbor < vertex_count_2)) (PreH8 : (edge_exists = ((@Znth Z) (neighbor) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z)))) (0)))) (PreH9 : (ZSimpleGraph.vertex_valid g vertex )) (PreH10 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex (neighbor + 1 ) visited_set2 )) (PreH11 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set2 )) (PreH12 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X )) (PreH13 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows )) (PreH14 : (((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) = vertex_count_2)) (PreH15 : (ZSimpleGraph.visited_values g values2 visited_set2 )),
  ((( &( "matrix" ) )) # Ptr  |-> matrix)
  **  ((( &( "visited" ) )) # Ptr  |-> visited_2)
  **  ((( &( "vertex_count" ) )) # Int  |-> vertex_count_2)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "neighbor" ) )) # Int  |-> neighbor)
  **  (IntPtrArray2.full matrix vertex_count_2 rows )
  **  (IntArray.full visited_2 vertex_count_2 values2 )
|--
  “ ((neighbor + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (neighbor + 1 )) ”
.

Definition dfs_adjacency_matrix_2Darray_safety_wit_6 :=
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (visited_set2: (Z -> Prop)) (values2: (@list Z)) (neighbor: Z) (edge_exists: Z)  (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : (0 < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (0 <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : (0 <= neighbor)) (PreH7 : (neighbor < vertex_count_2)) (PreH8 : (edge_exists = ((@Znth Z) (neighbor) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z)))) (0)))) (PreH9 : (ZSimpleGraph.vertex_valid g vertex )) (PreH10 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex (neighbor + 1 ) visited_set2 )) (PreH11 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set2 )) (PreH12 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X )) (PreH13 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows )) (PreH14 : (((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) = vertex_count_2)) (PreH15 : (ZSimpleGraph.visited_values g values2 visited_set2 )),
  ((( &( "matrix" ) )) # Ptr  |-> matrix)
  **  ((( &( "visited" ) )) # Ptr  |-> visited_2)
  **  ((( &( "vertex_count" ) )) # Int  |-> vertex_count_2)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "neighbor" ) )) # Int  |-> neighbor)
  **  (IntPtrArray2.full matrix vertex_count_2 rows )
  **  (IntArray.full visited_2 vertex_count_2 values2 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition dfs_adjacency_matrix_2Darray_entail_wit_1 :=
(
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z)  (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : (0 < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex )) (PreH5 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set)) (DFSAdjacencyMatrix2Darray.dfs_program (g) (vertex)) X )),
  (DFSAdjacencyMatrix2Darray.store_graph matrix g rows )
  **  (DFSAdjacencyMatrix2Darray.visited visited_2 g visited_set )
|--
  EX (values: (@list Z)) ,
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set)) (DFSAdjacencyMatrix2Darray.dfs_program (g) (vertex)) X ) ”
  &&  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows ) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) = vertex_count_2) ”
  &&  “ (ZSimpleGraph.visited_values g values visited_set ) ”
  &&  (IntPtrArray2.full matrix vertex_count_2 rows )
  **  (IntArray.full visited_2 vertex_count_2 values )
) \/
(
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z)  (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : (0 < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex )) (PreH5 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set)) (DFSAdjacencyMatrix2Darray.dfs_program (g) (vertex)) X )),
  (DFSAdjacencyMatrix2Darray.store_graph matrix g rows )
  **  (DFSAdjacencyMatrix2Darray.visited visited_2 g visited_set )
|--
  EX (values: (@list Z)) ,
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set)) (DFSAdjacencyMatrix2Darray.dfs_program (g) (vertex)) X ) ”
  &&  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows ) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) = vertex_count_2) ”
  &&  “ (ZSimpleGraph.visited_values g values visited_set ) ”
  &&  (IntPtrArray2.full matrix vertex_count_2 rows )
  **  (IntArray.full visited_2 vertex_count_2 values )
).

Definition dfs_adjacency_matrix_2Darray_entail_wit_2 :=
(
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (values: (@list Z))  (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : (0 < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (0 <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : (ZSimpleGraph.vertex_valid g vertex )) (PreH7 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set)) (DFSAdjacencyMatrix2Darray.dfs_program (g) (vertex)) X )) (PreH8 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows )) (PreH9 : (((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) = vertex_count_2)) (PreH10 : (ZSimpleGraph.visited_values g values visited_set )),
  (IntArray.full visited_2 vertex_count_2 ((@replace_Znth Z) (vertex) (1) (values)) )
  **  (IntPtrArray2.full matrix vertex_count_2 rows )
|--
  EX (visited_set1: (Z -> Prop))  (values1: (@list Z)) ,
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= vertex_count_2) ”
  &&  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex 0 visited_set1 ) ”
  &&  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set1 ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set1)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X ) ”
  &&  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows ) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) = vertex_count_2) ”
  &&  “ (ZSimpleGraph.visited_values g values1 visited_set1 ) ”
  &&  (IntPtrArray2.full matrix vertex_count_2 rows )
  **  (IntArray.full visited_2 vertex_count_2 values1 )
) \/
(
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (vertex_count_2: Z) (vertex: Z) (values: (@list Z))  (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : (0 < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (0 <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : (ZSimpleGraph.vertex_valid g vertex )) (PreH7 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set)) (DFSAdjacencyMatrix2Darray.dfs_program (g) (vertex)) X )) (PreH8 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows )) (PreH9 : (((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) = vertex_count_2)) (PreH10 : (ZSimpleGraph.visited_values g values visited_set )),
  TT && emp 
|--
  EX (visited_set1: (Z -> Prop)) ,
  “ (0 <= 0) ”
  &&  “ (0 <= (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex 0 visited_set1 ) ”
  &&  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set1 ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set1)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X ) ”
  &&  “ (ZSimpleGraph.visited_values g ((@replace_Znth Z) (vertex) (1) (values)) visited_set1 ) ”
  &&  emp
).

Definition dfs_adjacency_matrix_2Darray_entail_wit_3 :=
(
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (visited_set1: (Z -> Prop)) (values1: (@list Z)) (neighbor: Z)  (PreH1 : (neighbor < vertex_count_2)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : (0 < vertex_count_2)) (PreH4 : (vertex_count_2 < INT_MAX)) (PreH5 : (0 <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex )) (PreH8 : (0 <= neighbor)) (PreH9 : (neighbor <= vertex_count_2)) (PreH10 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor visited_set1 )) (PreH11 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set1 )) (PreH12 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set1)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X )) (PreH13 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows )) (PreH14 : (((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) = vertex_count_2)) (PreH15 : (ZSimpleGraph.visited_values g values1 visited_set1 )),
  (IntPtrArray2.full matrix vertex_count_2 rows )
  **  (IntArray.full visited_2 vertex_count_2 values1 )
|--
  EX (scan_visited_set: (Z -> Prop))  (scan_values: (@list Z))  (row_ptr: Z) ,
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (0 <= neighbor) ”
  &&  “ (neighbor < vertex_count_2) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor scan_visited_set ) ”
  &&  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set scan_visited_set ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (scan_visited_set)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X ) ”
  &&  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows ) ”
  &&  “ (ZSimpleGraph.visited_values g scan_values scan_visited_set ) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) = vertex_count_2) ”
  &&  (IntPtrArray2.missing_i matrix vertex_count_2 vertex row_ptr rows )
  **  (((matrix + (vertex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) ((@Znth (@list Z)) (vertex) (rows) ((@nil Z))) )
  **  (IntArray.full visited_2 vertex_count_2 scan_values )
) \/
(
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (vertex: Z) (visited_set1: (Z -> Prop)) (values1: (@list Z)) (neighbor: Z) (row_ptr: Z)  `(Inhabited (@list Z)) (PreH1 : (neighbor < vertex_count_2)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : (0 < vertex_count_2)) (PreH4 : (vertex_count_2 < INT_MAX)) (PreH5 : (0 <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex )) (PreH8 : (0 <= neighbor)) (PreH9 : (neighbor <= vertex_count_2)) (PreH10 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor visited_set1 )) (PreH11 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set1 )) (PreH12 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set1)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X )) (PreH13 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows )) (PreH14 : (((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) = vertex_count_2)) (PreH15 : (ZSimpleGraph.visited_values g values1 visited_set1 )),
  (IntArray.full row_ptr ((@Zlength Z) ((Znth vertex rows inhabitant))) (Znth vertex rows inhabitant) )
  **  (IntPtrArray2.missing_i matrix vertex_count_2 vertex row_ptr rows )
|--
  EX (scan_visited_set: (Z -> Prop)) ,
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (0 <= neighbor) ”
  &&  “ (neighbor < vertex_count_2) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor scan_visited_set ) ”
  &&  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set scan_visited_set ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (scan_visited_set)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X ) ”
  &&  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows ) ”
  &&  “ (ZSimpleGraph.visited_values g values1 scan_visited_set ) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) = vertex_count_2) ”
  &&  (IntPtrArray2.missing_i matrix vertex_count_2 vertex row_ptr rows )
  **  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) ((@Znth (@list Z)) (vertex) (rows) ((@nil Z))) )
).

Definition dfs_adjacency_matrix_2Darray_entail_wit_4 :=
(
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (scan_visited_set: (Z -> Prop)) (scan_values: (@list Z)) (row_ptr: Z) (neighbor: Z)  (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : (0 < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (0 <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : (0 <= neighbor)) (PreH7 : (neighbor < vertex_count_2)) (PreH8 : (ZSimpleGraph.vertex_valid g vertex )) (PreH9 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor scan_visited_set )) (PreH10 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set scan_visited_set )) (PreH11 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (scan_visited_set)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X )) (PreH12 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows )) (PreH13 : (ZSimpleGraph.visited_values g scan_values scan_visited_set )) (PreH14 : (((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) = vertex_count_2)),
  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) ((@Znth (@list Z)) (vertex) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i matrix vertex_count_2 vertex row_ptr rows )
  **  (((matrix + (vertex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full visited_2 vertex_count_2 scan_values )
|--
  EX (scan_visited_set2: (Z -> Prop))  (scan_values2: (@list Z)) ,
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (0 <= neighbor) ”
  &&  “ (neighbor < vertex_count_2) ”
  &&  “ ((Znth neighbor ((@Znth (@list Z)) (vertex) (rows) ((@nil Z))) 0) = ((@Znth Z) (neighbor) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z)))) (0))) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor scan_visited_set2 ) ”
  &&  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set scan_visited_set2 ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (scan_visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X ) ”
  &&  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows ) ”
  &&  “ (ZSimpleGraph.visited_values g scan_values2 scan_visited_set2 ) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) = vertex_count_2) ”
  &&  (IntPtrArray2.full matrix vertex_count_2 rows )
  **  (IntArray.full visited_2 vertex_count_2 scan_values2 )
) \/
(
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (vertex: Z) (scan_visited_set: (Z -> Prop)) (scan_values: (@list Z)) (row_ptr: Z) (neighbor: Z)  (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : (0 < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (0 <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : (0 <= neighbor)) (PreH7 : (neighbor < vertex_count_2)) (PreH8 : (ZSimpleGraph.vertex_valid g vertex )) (PreH9 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor scan_visited_set )) (PreH10 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set scan_visited_set )) (PreH11 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (scan_visited_set)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X )) (PreH12 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows )) (PreH13 : (ZSimpleGraph.visited_values g scan_values scan_visited_set )) (PreH14 : (((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) = vertex_count_2)),
  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) ((@Znth (@list Z)) (vertex) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i matrix vertex_count_2 vertex row_ptr rows )
  **  (((matrix + (vertex * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  EX (scan_visited_set2: (Z -> Prop)) ,
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (0 <= neighbor) ”
  &&  “ (neighbor < vertex_count_2) ”
  &&  “ ((Znth neighbor ((@Znth (@list Z)) (vertex) (rows) ((@nil Z))) 0) = ((@Znth Z) (neighbor) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z)))) (0))) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor scan_visited_set2 ) ”
  &&  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set scan_visited_set2 ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (scan_visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X ) ”
  &&  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows ) ”
  &&  “ (ZSimpleGraph.visited_values g scan_values scan_visited_set2 ) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) = vertex_count_2) ”
  &&  (IntPtrArray2.full matrix vertex_count_2 rows )
).

Definition dfs_adjacency_matrix_2Darray_entail_wit_5 :=
(
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (scan_visited_set2: (Z -> Prop)) (scan_values2: (@list Z)) (neighbor: Z) (edge_exists: Z)  (PreH1 : ((Znth neighbor scan_values2 0) = 0)) (PreH2 : (edge_exists <> 0)) (PreH3 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH4 : (0 < vertex_count_2)) (PreH5 : (vertex_count_2 < INT_MAX)) (PreH6 : (0 <= vertex)) (PreH7 : (vertex < vertex_count_2)) (PreH8 : (0 <= neighbor)) (PreH9 : (neighbor < vertex_count_2)) (PreH10 : (edge_exists = ((@Znth Z) (neighbor) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z)))) (0)))) (PreH11 : (ZSimpleGraph.vertex_valid g vertex )) (PreH12 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor scan_visited_set2 )) (PreH13 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set scan_visited_set2 )) (PreH14 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (scan_visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X )) (PreH15 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows )) (PreH16 : (ZSimpleGraph.visited_values g scan_values2 scan_visited_set2 )) (PreH17 : (((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) = vertex_count_2)),
  (IntArray.full visited_2 vertex_count_2 scan_values2 )
  **  (IntPtrArray2.full matrix vertex_count_2 rows )
|--
  EX (call_visited_set: (Z -> Prop)) ,
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (0 <= neighbor) ”
  &&  “ (neighbor < vertex_count_2) ”
  &&  “ (edge_exists = ((@Znth Z) (neighbor) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z)))) (0))) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (ZSimpleGraph.vertex_valid g neighbor ) ”
  &&  “ (ZSimpleGraph.graph_step g vertex neighbor ) ”
  &&  “ ~((call_visited_set neighbor )) ”
  &&  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows ) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) = vertex_count_2) ”
  &&  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor call_visited_set ) ”
  &&  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set call_visited_set ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (call_visited_set)) ((@Monad.bind ( StateRelMonad.M  (Z -> Prop)) _ unit unit) ((DFSAdjacencyMatrix2Darray.dfs_program (g) (neighbor))) ((DFSAdjacencyMatrix2Darray.dfs_continue (g) (vertex)))) X ) ”
  &&  (DFSAdjacencyMatrix2Darray.store_graph matrix g rows )
  **  (DFSAdjacencyMatrix2Darray.visited visited_2 g call_visited_set )
) \/
(
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (scan_visited_set2: (Z -> Prop)) (scan_values2: (@list Z)) (neighbor: Z) (edge_exists: Z)  (PreH1 : ((Znth neighbor scan_values2 0) = 0)) (PreH2 : (edge_exists <> 0)) (PreH3 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH4 : (0 < vertex_count_2)) (PreH5 : (vertex_count_2 < INT_MAX)) (PreH6 : (0 <= vertex)) (PreH7 : (vertex < vertex_count_2)) (PreH8 : (0 <= neighbor)) (PreH9 : (neighbor < vertex_count_2)) (PreH10 : (edge_exists = ((@Znth Z) (neighbor) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z)))) (0)))) (PreH11 : (ZSimpleGraph.vertex_valid g vertex )) (PreH12 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor scan_visited_set2 )) (PreH13 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set scan_visited_set2 )) (PreH14 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (scan_visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X )) (PreH15 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows )) (PreH16 : (ZSimpleGraph.visited_values g scan_values2 scan_visited_set2 )) (PreH17 : (((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) = vertex_count_2)),
  (IntArray.full visited_2 vertex_count_2 scan_values2 )
  **  (IntPtrArray2.full matrix vertex_count_2 rows )
|--
  EX (call_visited_set: (Z -> Prop)) ,
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (0 <= neighbor) ”
  &&  “ (neighbor < vertex_count_2) ”
  &&  “ (edge_exists = ((@Znth Z) (neighbor) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z)))) (0))) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (ZSimpleGraph.vertex_valid g neighbor ) ”
  &&  “ (ZSimpleGraph.graph_step g vertex neighbor ) ”
  &&  “ ~((call_visited_set neighbor )) ”
  &&  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows ) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) = vertex_count_2) ”
  &&  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor call_visited_set ) ”
  &&  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set call_visited_set ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (call_visited_set)) ((@Monad.bind ( StateRelMonad.M  (Z -> Prop)) _ unit unit) ((DFSAdjacencyMatrix2Darray.dfs_program (g) (neighbor))) ((DFSAdjacencyMatrix2Darray.dfs_continue (g) (vertex)))) X ) ”
  &&  (DFSAdjacencyMatrix2Darray.store_graph matrix g rows )
  **  (DFSAdjacencyMatrix2Darray.visited visited_2 g call_visited_set )
).

Definition dfs_adjacency_matrix_2Darray_entail_wit_6_1 :=
(
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (call_visited_set: (Z -> Prop)) (neighbor: Z) (edge_exists: Z) (bind_visited_set: (Z -> Prop))  (PreH1 : (DFSAdjacencyMatrix2Darray.visited_extension call_visited_set bind_visited_set )) (PreH2 : (bind_visited_set neighbor )) (PreH3 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (bind_visited_set)) ((@applyf unit (@ StateRelMonad.M  (Z -> Prop) unit)) ((DFSAdjacencyMatrix2Darray.dfs_continue (g) (vertex))) (tt)) X )) (PreH4 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH5 : (0 < vertex_count_2)) (PreH6 : (vertex_count_2 < INT_MAX)) (PreH7 : (0 <= vertex)) (PreH8 : (vertex < vertex_count_2)) (PreH9 : (0 <= neighbor)) (PreH10 : (neighbor < vertex_count_2)) (PreH11 : (edge_exists = ((@Znth Z) (neighbor) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z)))) (0)))) (PreH12 : (ZSimpleGraph.vertex_valid g vertex )) (PreH13 : (ZSimpleGraph.vertex_valid g neighbor )) (PreH14 : (ZSimpleGraph.graph_step g vertex neighbor )) (PreH15 : ~((call_visited_set neighbor ))) (PreH16 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows )) (PreH17 : (((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) = vertex_count_2)) (PreH18 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor call_visited_set )) (PreH19 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set call_visited_set )),
  (DFSAdjacencyMatrix2Darray.store_graph matrix g rows )
  **  (DFSAdjacencyMatrix2Darray.visited visited_2 g bind_visited_set )
|--
  EX (visited_set2: (Z -> Prop))  (values2: (@list Z)) ,
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (0 <= neighbor) ”
  &&  “ (neighbor < vertex_count_2) ”
  &&  “ (edge_exists = ((@Znth Z) (neighbor) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z)))) (0))) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex (neighbor + 1 ) visited_set2 ) ”
  &&  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set2 ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X ) ”
  &&  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows ) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) = vertex_count_2) ”
  &&  “ (ZSimpleGraph.visited_values g values2 visited_set2 ) ”
  &&  (IntPtrArray2.full matrix vertex_count_2 rows )
  **  (IntArray.full visited_2 vertex_count_2 values2 )
) \/
(
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (call_visited_set: (Z -> Prop)) (neighbor: Z) (edge_exists: Z) (bind_visited_set: (Z -> Prop))  (PreH1 : (DFSAdjacencyMatrix2Darray.visited_extension call_visited_set bind_visited_set )) (PreH2 : (bind_visited_set neighbor )) (PreH3 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (bind_visited_set)) ((@applyf unit (@ StateRelMonad.M  (Z -> Prop) unit)) ((DFSAdjacencyMatrix2Darray.dfs_continue (g) (vertex))) (tt)) X )) (PreH4 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH5 : (0 < vertex_count_2)) (PreH6 : (vertex_count_2 < INT_MAX)) (PreH7 : (0 <= vertex)) (PreH8 : (vertex < vertex_count_2)) (PreH9 : (0 <= neighbor)) (PreH10 : (neighbor < vertex_count_2)) (PreH11 : (edge_exists = ((@Znth Z) (neighbor) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z)))) (0)))) (PreH12 : (ZSimpleGraph.vertex_valid g vertex )) (PreH13 : (ZSimpleGraph.vertex_valid g neighbor )) (PreH14 : (ZSimpleGraph.graph_step g vertex neighbor )) (PreH15 : ~((call_visited_set neighbor ))) (PreH16 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows )) (PreH17 : (((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) = vertex_count_2)) (PreH18 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor call_visited_set )) (PreH19 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set call_visited_set )),
  (DFSAdjacencyMatrix2Darray.store_graph matrix g rows )
  **  (DFSAdjacencyMatrix2Darray.visited visited_2 g bind_visited_set )
|--
  EX (visited_set2: (Z -> Prop))  (values2: (@list Z)) ,
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (0 <= neighbor) ”
  &&  “ (neighbor < vertex_count_2) ”
  &&  “ (edge_exists = ((@Znth Z) (neighbor) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z)))) (0))) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex (neighbor + 1 ) visited_set2 ) ”
  &&  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set2 ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X ) ”
  &&  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows ) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) = vertex_count_2) ”
  &&  “ (ZSimpleGraph.visited_values g values2 visited_set2 ) ”
  &&  (IntPtrArray2.full matrix vertex_count_2 rows )
  **  (IntArray.full visited_2 vertex_count_2 values2 )
).

Definition dfs_adjacency_matrix_2Darray_entail_wit_6_2 :=
(
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (scan_visited_set2: (Z -> Prop)) (scan_values2: (@list Z)) (neighbor: Z) (edge_exists: Z)  (PreH1 : (edge_exists = 0)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : (0 < vertex_count_2)) (PreH4 : (vertex_count_2 < INT_MAX)) (PreH5 : (0 <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (0 <= neighbor)) (PreH8 : (neighbor < vertex_count_2)) (PreH9 : (edge_exists = ((@Znth Z) (neighbor) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z)))) (0)))) (PreH10 : (ZSimpleGraph.vertex_valid g vertex )) (PreH11 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor scan_visited_set2 )) (PreH12 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set scan_visited_set2 )) (PreH13 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (scan_visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X )) (PreH14 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows )) (PreH15 : (ZSimpleGraph.visited_values g scan_values2 scan_visited_set2 )) (PreH16 : (((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) = vertex_count_2)),
  (IntPtrArray2.full matrix vertex_count_2 rows )
  **  (IntArray.full visited_2 vertex_count_2 scan_values2 )
|--
  EX (visited_set2: (Z -> Prop))  (values2: (@list Z)) ,
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (0 <= neighbor) ”
  &&  “ (neighbor < vertex_count_2) ”
  &&  “ (edge_exists = ((@Znth Z) (neighbor) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z)))) (0))) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex (neighbor + 1 ) visited_set2 ) ”
  &&  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set2 ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X ) ”
  &&  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows ) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) = vertex_count_2) ”
  &&  “ (ZSimpleGraph.visited_values g values2 visited_set2 ) ”
  &&  (IntPtrArray2.full matrix vertex_count_2 rows )
  **  (IntArray.full visited_2 vertex_count_2 values2 )
) \/
(
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (vertex_count_2: Z) (vertex: Z) (scan_visited_set2: (Z -> Prop)) (scan_values2: (@list Z)) (neighbor: Z) (edge_exists: Z)  (PreH1 : (edge_exists = 0)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : (0 < vertex_count_2)) (PreH4 : (vertex_count_2 < INT_MAX)) (PreH5 : (0 <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (0 <= neighbor)) (PreH8 : (neighbor < vertex_count_2)) (PreH9 : (edge_exists = ((@Znth Z) (neighbor) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z)))) (0)))) (PreH10 : (ZSimpleGraph.vertex_valid g vertex )) (PreH11 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor scan_visited_set2 )) (PreH12 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set scan_visited_set2 )) (PreH13 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (scan_visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X )) (PreH14 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows )) (PreH15 : (ZSimpleGraph.visited_values g scan_values2 scan_visited_set2 )) (PreH16 : (((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) = vertex_count_2)),
  TT && emp 
|--
  EX (visited_set2: (Z -> Prop)) ,
  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex (neighbor + 1 ) visited_set2 ) ”
  &&  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set2 ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X ) ”
  &&  “ (ZSimpleGraph.visited_values g scan_values2 visited_set2 ) ”
  &&  emp
).

Definition dfs_adjacency_matrix_2Darray_entail_wit_6_3 :=
(
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (scan_visited_set2: (Z -> Prop)) (scan_values2: (@list Z)) (neighbor: Z) (edge_exists: Z)  (PreH1 : ((Znth neighbor scan_values2 0) <> 0)) (PreH2 : (edge_exists <> 0)) (PreH3 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH4 : (0 < vertex_count_2)) (PreH5 : (vertex_count_2 < INT_MAX)) (PreH6 : (0 <= vertex)) (PreH7 : (vertex < vertex_count_2)) (PreH8 : (0 <= neighbor)) (PreH9 : (neighbor < vertex_count_2)) (PreH10 : (edge_exists = ((@Znth Z) (neighbor) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z)))) (0)))) (PreH11 : (ZSimpleGraph.vertex_valid g vertex )) (PreH12 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor scan_visited_set2 )) (PreH13 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set scan_visited_set2 )) (PreH14 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (scan_visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X )) (PreH15 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows )) (PreH16 : (ZSimpleGraph.visited_values g scan_values2 scan_visited_set2 )) (PreH17 : (((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) = vertex_count_2)),
  (IntArray.full visited_2 vertex_count_2 scan_values2 )
  **  (IntPtrArray2.full matrix vertex_count_2 rows )
|--
  EX (visited_set2: (Z -> Prop))  (values2: (@list Z)) ,
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (0 <= neighbor) ”
  &&  “ (neighbor < vertex_count_2) ”
  &&  “ (edge_exists = ((@Znth Z) (neighbor) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z)))) (0))) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex (neighbor + 1 ) visited_set2 ) ”
  &&  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set2 ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X ) ”
  &&  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows ) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) = vertex_count_2) ”
  &&  “ (ZSimpleGraph.visited_values g values2 visited_set2 ) ”
  &&  (IntPtrArray2.full matrix vertex_count_2 rows )
  **  (IntArray.full visited_2 vertex_count_2 values2 )
) \/
(
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (vertex_count_2: Z) (vertex: Z) (scan_visited_set2: (Z -> Prop)) (scan_values2: (@list Z)) (neighbor: Z) (edge_exists: Z)  (PreH1 : ((Znth neighbor scan_values2 0) <> 0)) (PreH2 : (edge_exists <> 0)) (PreH3 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH4 : (0 < vertex_count_2)) (PreH5 : (vertex_count_2 < INT_MAX)) (PreH6 : (0 <= vertex)) (PreH7 : (vertex < vertex_count_2)) (PreH8 : (0 <= neighbor)) (PreH9 : (neighbor < vertex_count_2)) (PreH10 : (edge_exists = ((@Znth Z) (neighbor) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z)))) (0)))) (PreH11 : (ZSimpleGraph.vertex_valid g vertex )) (PreH12 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor scan_visited_set2 )) (PreH13 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set scan_visited_set2 )) (PreH14 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (scan_visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X )) (PreH15 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows )) (PreH16 : (ZSimpleGraph.visited_values g scan_values2 scan_visited_set2 )) (PreH17 : (((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) = vertex_count_2)),
  TT && emp 
|--
  EX (visited_set2: (Z -> Prop)) ,
  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex (neighbor + 1 ) visited_set2 ) ”
  &&  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set2 ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X ) ”
  &&  “ (ZSimpleGraph.visited_values g scan_values2 visited_set2 ) ”
  &&  emp
).

Definition dfs_adjacency_matrix_2Darray_entail_wit_7 :=
(
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (visited_set2: (Z -> Prop)) (values2: (@list Z)) (neighbor: Z) (edge_exists: Z)  (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : (0 < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (0 <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : (0 <= neighbor)) (PreH7 : (neighbor < vertex_count_2)) (PreH8 : (edge_exists = ((@Znth Z) (neighbor) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z)))) (0)))) (PreH9 : (ZSimpleGraph.vertex_valid g vertex )) (PreH10 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex (neighbor + 1 ) visited_set2 )) (PreH11 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set2 )) (PreH12 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X )) (PreH13 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows )) (PreH14 : (((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) = vertex_count_2)) (PreH15 : (ZSimpleGraph.visited_values g values2 visited_set2 )),
  (IntPtrArray2.full matrix vertex_count_2 rows )
  **  (IntArray.full visited_2 vertex_count_2 values2 )
|--
  EX (visited_set1: (Z -> Prop))  (values1: (@list Z)) ,
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (0 <= (neighbor + 1 )) ”
  &&  “ ((neighbor + 1 ) <= vertex_count_2) ”
  &&  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex (neighbor + 1 ) visited_set1 ) ”
  &&  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set1 ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set1)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X ) ”
  &&  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows ) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) = vertex_count_2) ”
  &&  “ (ZSimpleGraph.visited_values g values1 visited_set1 ) ”
  &&  (IntPtrArray2.full matrix vertex_count_2 rows )
  **  (IntArray.full visited_2 vertex_count_2 values1 )
) \/
(
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (vertex_count_2: Z) (vertex: Z) (visited_set2: (Z -> Prop)) (values2: (@list Z)) (neighbor: Z) (edge_exists: Z)  (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : (0 < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (0 <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : (0 <= neighbor)) (PreH7 : (neighbor < vertex_count_2)) (PreH8 : (edge_exists = ((@Znth Z) (neighbor) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z)))) (0)))) (PreH9 : (ZSimpleGraph.vertex_valid g vertex )) (PreH10 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex (neighbor + 1 ) visited_set2 )) (PreH11 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set2 )) (PreH12 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X )) (PreH13 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows )) (PreH14 : (((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) = vertex_count_2)) (PreH15 : (ZSimpleGraph.visited_values g values2 visited_set2 )),
  TT && emp 
|--
  EX (visited_set1: (Z -> Prop)) ,
  “ (0 <= (neighbor + 1 )) ”
  &&  “ ((neighbor + 1 ) <= (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex (neighbor + 1 ) visited_set1 ) ”
  &&  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set1 ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set1)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X ) ”
  &&  “ (ZSimpleGraph.visited_values g values2 visited_set1 ) ”
  &&  emp
).

Definition dfs_adjacency_matrix_2Darray_return_wit_1 :=
(
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (visited_set1: (Z -> Prop)) (values1: (@list Z)) (neighbor: Z)  (PreH1 : (neighbor >= vertex_count_2)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : (0 < vertex_count_2)) (PreH4 : (vertex_count_2 < INT_MAX)) (PreH5 : (0 <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex )) (PreH8 : (0 <= neighbor)) (PreH9 : (neighbor <= vertex_count_2)) (PreH10 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor visited_set1 )) (PreH11 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set1 )) (PreH12 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set1)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X )) (PreH13 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows )) (PreH14 : (((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) = vertex_count_2)) (PreH15 : (ZSimpleGraph.visited_values g values1 visited_set1 )),
  (IntPtrArray2.full matrix vertex_count_2 rows )
  **  (IntArray.full visited_2 vertex_count_2 values1 )
|--
  EX (low_visited_set: (Z -> Prop)) ,
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set low_visited_set ) ”
  &&  “ (low_visited_set vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (low_visited_set)) ((@Monad.ret ( StateRelMonad.M  (Z -> Prop)) _ unit) (tt)) X ) ”
  &&  (DFSAdjacencyMatrix2Darray.store_graph matrix g rows )
  **  (DFSAdjacencyMatrix2Darray.visited visited_2 g low_visited_set )
) \/
(
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (visited_set1: (Z -> Prop)) (values1: (@list Z)) (neighbor: Z)  (PreH1 : (neighbor >= vertex_count_2)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : (0 < vertex_count_2)) (PreH4 : (vertex_count_2 < INT_MAX)) (PreH5 : (0 <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex )) (PreH8 : (0 <= neighbor)) (PreH9 : (neighbor <= vertex_count_2)) (PreH10 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor visited_set1 )) (PreH11 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set1 )) (PreH12 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set1)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X )) (PreH13 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows )) (PreH14 : (((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) = vertex_count_2)) (PreH15 : (ZSimpleGraph.visited_values g values1 visited_set1 )),
  (IntPtrArray2.full matrix vertex_count_2 rows )
  **  (IntArray.full visited_2 vertex_count_2 values1 )
|--
  EX (low_visited_set: (Z -> Prop)) ,
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set low_visited_set ) ”
  &&  “ (low_visited_set vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (low_visited_set)) ((@Monad.ret ( StateRelMonad.M  (Z -> Prop)) _ unit) (tt)) X ) ”
  &&  (DFSAdjacencyMatrix2Darray.store_graph matrix g rows )
  **  (DFSAdjacencyMatrix2Darray.visited visited_2 g low_visited_set )
).

Definition dfs_adjacency_matrix_2Darray_partial_solve_wit_1 :=
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (values: (@list Z))  (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : (0 < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (0 <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : (ZSimpleGraph.vertex_valid g vertex )) (PreH7 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set)) (DFSAdjacencyMatrix2Darray.dfs_program (g) (vertex)) X )) (PreH8 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows )) (PreH9 : (((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) = vertex_count_2)) (PreH10 : (ZSimpleGraph.visited_values g values visited_set )),
  (IntPtrArray2.full matrix vertex_count_2 rows )
  **  (IntArray.full visited_2 vertex_count_2 values )
|--
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set)) (DFSAdjacencyMatrix2Darray.dfs_program (g) (vertex)) X ) ”
  &&  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows ) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) = vertex_count_2) ”
  &&  “ (ZSimpleGraph.visited_values g values visited_set ) ”
  &&  (((visited_2 + (vertex * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i visited_2 vertex 0 vertex_count_2 values )
  **  (IntPtrArray2.full matrix vertex_count_2 rows )
.

Definition dfs_adjacency_matrix_2Darray_partial_solve_wit_2 :=
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (scan_visited_set: (Z -> Prop)) (scan_values: (@list Z)) (row_ptr: Z) (neighbor: Z)  (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : (0 < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (0 <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : (0 <= neighbor)) (PreH7 : (neighbor < vertex_count_2)) (PreH8 : (ZSimpleGraph.vertex_valid g vertex )) (PreH9 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor scan_visited_set )) (PreH10 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set scan_visited_set )) (PreH11 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (scan_visited_set)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X )) (PreH12 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows )) (PreH13 : (ZSimpleGraph.visited_values g scan_values scan_visited_set )) (PreH14 : (((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) = vertex_count_2)),
  (IntPtrArray2.missing_i matrix vertex_count_2 vertex row_ptr rows )
  **  (((matrix + (vertex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) ((@Znth (@list Z)) (vertex) (rows) ((@nil Z))) )
  **  (IntArray.full visited_2 vertex_count_2 scan_values )
|--
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (0 <= neighbor) ”
  &&  “ (neighbor < vertex_count_2) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor scan_visited_set ) ”
  &&  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set scan_visited_set ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (scan_visited_set)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X ) ”
  &&  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows ) ”
  &&  “ (ZSimpleGraph.visited_values g scan_values scan_visited_set ) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) = vertex_count_2) ”
  &&  (((row_ptr + (neighbor * sizeof(INT)))) # Int  |-> (Znth neighbor ((@Znth (@list Z)) (vertex) (rows) ((@nil Z))) 0))
  **  (IntArray.missing_i row_ptr neighbor 0 ((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) ((@Znth (@list Z)) (vertex) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i matrix vertex_count_2 vertex row_ptr rows )
  **  (((matrix + (vertex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full visited_2 vertex_count_2 scan_values )
.

Definition dfs_adjacency_matrix_2Darray_partial_solve_wit_3 :=
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (scan_visited_set2: (Z -> Prop)) (scan_values2: (@list Z)) (neighbor: Z) (edge_exists: Z)  (PreH1 : (edge_exists <> 0)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : (0 < vertex_count_2)) (PreH4 : (vertex_count_2 < INT_MAX)) (PreH5 : (0 <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (0 <= neighbor)) (PreH8 : (neighbor < vertex_count_2)) (PreH9 : (edge_exists = ((@Znth Z) (neighbor) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z)))) (0)))) (PreH10 : (ZSimpleGraph.vertex_valid g vertex )) (PreH11 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor scan_visited_set2 )) (PreH12 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set scan_visited_set2 )) (PreH13 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (scan_visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X )) (PreH14 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows )) (PreH15 : (ZSimpleGraph.visited_values g scan_values2 scan_visited_set2 )) (PreH16 : (((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) = vertex_count_2)),
  (IntPtrArray2.full matrix vertex_count_2 rows )
  **  (IntArray.full visited_2 vertex_count_2 scan_values2 )
|--
  “ (edge_exists <> 0) ”
  &&  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (0 <= neighbor) ”
  &&  “ (neighbor < vertex_count_2) ”
  &&  “ (edge_exists = ((@Znth Z) (neighbor) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z)))) (0))) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor scan_visited_set2 ) ”
  &&  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set scan_visited_set2 ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (scan_visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X ) ”
  &&  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows ) ”
  &&  “ (ZSimpleGraph.visited_values g scan_values2 scan_visited_set2 ) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) = vertex_count_2) ”
  &&  (((visited_2 + (neighbor * sizeof(INT)))) # Int  |-> (Znth neighbor scan_values2 0))
  **  (IntArray.missing_i visited_2 neighbor 0 vertex_count_2 scan_values2 )
  **  (IntPtrArray2.full matrix vertex_count_2 rows )
.

Definition dfs_adjacency_matrix_2Darray_partial_solve_wit_4 :=
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (call_visited_set: (Z -> Prop)) (neighbor: Z) (edge_exists: Z)  (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : (0 < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (0 <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : (0 <= neighbor)) (PreH7 : (neighbor < vertex_count_2)) (PreH8 : (edge_exists = ((@Znth Z) (neighbor) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z)))) (0)))) (PreH9 : (ZSimpleGraph.vertex_valid g vertex )) (PreH10 : (ZSimpleGraph.vertex_valid g neighbor )) (PreH11 : (ZSimpleGraph.graph_step g vertex neighbor )) (PreH12 : ~((call_visited_set neighbor ))) (PreH13 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows )) (PreH14 : (((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) = vertex_count_2)) (PreH15 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor call_visited_set )) (PreH16 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set call_visited_set )) (PreH17 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (call_visited_set)) ((@Monad.bind ( StateRelMonad.M  (Z -> Prop)) _ unit unit) ((DFSAdjacencyMatrix2Darray.dfs_program (g) (neighbor))) ((DFSAdjacencyMatrix2Darray.dfs_continue (g) (vertex)))) X )),
  (DFSAdjacencyMatrix2Darray.store_graph matrix g rows )
  **  (DFSAdjacencyMatrix2Darray.visited visited_2 g call_visited_set )
|--
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g neighbor ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (call_visited_set)) ((@Monad.bind ( StateRelMonad.M  (Z -> Prop)) _ unit unit) ((DFSAdjacencyMatrix2Darray.dfs_program (g) (neighbor))) ((DFSAdjacencyMatrix2Darray.dfs_continue (g) (vertex)))) X ) ”
  &&  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (0 <= neighbor) ”
  &&  “ (neighbor < vertex_count_2) ”
  &&  “ (edge_exists = ((@Znth Z) (neighbor) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z)))) (0))) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (ZSimpleGraph.vertex_valid g neighbor ) ”
  &&  “ (ZSimpleGraph.graph_step g vertex neighbor ) ”
  &&  “ ~((call_visited_set neighbor )) ”
  &&  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows ) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) = vertex_count_2) ”
  &&  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor call_visited_set ) ”
  &&  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set call_visited_set ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (call_visited_set)) ((@Monad.bind ( StateRelMonad.M  (Z -> Prop)) _ unit unit) ((DFSAdjacencyMatrix2Darray.dfs_program (g) (neighbor))) ((DFSAdjacencyMatrix2Darray.dfs_continue (g) (vertex)))) X ) ”
  &&  (DFSAdjacencyMatrix2Darray.store_graph matrix g rows )
  **  (DFSAdjacencyMatrix2Darray.visited visited_2 g call_visited_set )
.

(* Shallow FunAssertion specs for dfs_adjacency_matrix_2Darray. *)
Definition dfs_adjacency_matrix_2Darray_sig : FuncSig := ([ *  * i32; i32;  * i32; i32], void)%ctype.

Definition dfs_adjacency_matrix_2Darray_low_level_spec : naive_C_Rules.Spec dfs_adjacency_matrix_2Darray_sig :=
  fun F =>
ALL (g: G),
ALL (rows: (@list (@list Z))),
ALL (visited_set: (Z -> Prop)),
ALL (X: (unit -> ((Z -> Prop) -> Prop))),
HoareFun ([ *  * i32; i32;  * i32; i32], void)%ctype
  (fun '((_ as matrix), ((_ as vertex_count_2), ((_ as visited_2), (_ as vertex)))) =>
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set)) (DFSAdjacencyMatrix2Darray.dfs_program (g) (vertex)) X ) ”
  &&  (DFSAdjacencyMatrix2Darray.store_graph matrix g rows )
  **  (DFSAdjacencyMatrix2Darray.visited visited_2 g visited_set )))
  (fun '((_ as matrix), ((_ as vertex_count_2), ((_ as visited_2), (_ as vertex)))) (_ : unit) =>
  (EX (low_visited_set: (Z -> Prop)) ,
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set low_visited_set ) ”
  &&  “ (low_visited_set vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (low_visited_set)) ((@Monad.ret ( StateRelMonad.M  (Z -> Prop)) _ unit) (tt)) X ) ”
  &&  (DFSAdjacencyMatrix2Darray.store_graph matrix g rows )
  **  (DFSAdjacencyMatrix2Darray.visited visited_2 g low_visited_set )))
  F.

Definition dfs_adjacency_matrix_2Darray_bind_spec : naive_C_Rules.Spec dfs_adjacency_matrix_2Darray_sig :=
  fun F =>
ALL B : Type,
ALL (g: G),
ALL (rows: (@list (@list Z))),
ALL (visited_set: (Z -> Prop)),
ALL (c: (unit -> (@ StateRelMonad.M  (Z -> Prop) B))),
ALL (X: (B -> ((Z -> Prop) -> Prop))),
HoareFun ([ *  * i32; i32;  * i32; i32], void)%ctype
  (fun '((_ as matrix), ((_ as vertex_count_2), ((_ as visited_2), (_ as vertex)))) =>
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) B) ((@eq (Z -> Prop)) (visited_set)) ((@Monad.bind ( StateRelMonad.M  (Z -> Prop)) _ unit B) ((DFSAdjacencyMatrix2Darray.dfs_program (g) (vertex))) (c)) X ) ”
  &&  (DFSAdjacencyMatrix2Darray.store_graph matrix g rows )
  **  (DFSAdjacencyMatrix2Darray.visited visited_2 g visited_set )))
  (fun '((_ as matrix), ((_ as vertex_count_2), ((_ as visited_2), (_ as vertex)))) (_ : unit) =>
  (EX (bind_visited_set: (Z -> Prop)) ,
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set bind_visited_set ) ”
  &&  “ (bind_visited_set vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) B) ((@eq (Z -> Prop)) (bind_visited_set)) ((@applyf unit (@ StateRelMonad.M  (Z -> Prop) B)) (c) (tt)) X ) ”
  &&  (DFSAdjacencyMatrix2Darray.store_graph matrix g rows )
  **  (DFSAdjacencyMatrix2Darray.visited visited_2 g bind_visited_set )))
  F.

Definition dfs_adjacency_matrix_2Darray_high_level_spec : naive_C_Rules.Spec dfs_adjacency_matrix_2Darray_sig :=
  fun F =>
ALL (g: G),
ALL (initial_visited_set: (Z -> Prop)),
HoareFun ([ *  * i32; i32;  * i32; i32], void)%ctype
  (fun '((_ as matrix), ((_ as vertex_count_2), ((_ as visited_2), (_ as vertex)))) =>
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (DFSAdjacencyMatrix2Darray.empty_visited initial_visited_set ) ”
  &&  (DFSAdjacencyMatrix2Darray.graph matrix g )
  **  (DFSAdjacencyMatrix2Darray.visited visited_2 g initial_visited_set )))
  (fun '((_ as matrix), ((_ as vertex_count_2), ((_ as visited_2), (_ as vertex)))) (_ : unit) =>
  (EX (high_visited_set: (Z -> Prop)) ,
  “ forall (v : Z), ((high_visited_set v ) -> (DFSAdjacencyMatrix2Darray.graph_reachable g vertex v )) ”
  &&  “ forall (v : Z), ((DFSAdjacencyMatrix2Darray.graph_reachable g vertex v ) -> (high_visited_set v )) ”
  &&  (DFSAdjacencyMatrix2Darray.graph matrix g )
  **  (DFSAdjacencyMatrix2Darray.visited visited_2 g high_visited_set )))
  F.

Definition dfs_adjacency_matrix_2Darray_low_level_spec_entail_bind_spec :=
forall (B: Type) (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (c: (unit -> (@ StateRelMonad.M  (Z -> Prop) B))) (X: (B -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) ,
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) B) ((@eq (Z -> Prop)) (visited_set)) ((@Monad.bind ( StateRelMonad.M  (Z -> Prop)) _ unit B) ((DFSAdjacencyMatrix2Darray.dfs_program (g) (vertex))) (c)) X ) ”
  &&  (DFSAdjacencyMatrix2Darray.store_graph matrix g rows )
  **  (DFSAdjacencyMatrix2Darray.visited visited_2 g visited_set ))
|--
EX (g_2: G) (rows_2: (@list (@list Z))) (visited_set_2: (Z -> Prop)) (X_2: (unit -> ((Z -> Prop) -> Prop))) ,
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g_2))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g_2 vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set_2)) (DFSAdjacencyMatrix2Darray.dfs_program (g_2) (vertex)) X_2 ) ”
  &&  (DFSAdjacencyMatrix2Darray.store_graph matrix g_2 rows_2 )
  **  (DFSAdjacencyMatrix2Darray.visited visited_2 g_2 visited_set_2 ))
  **
  (  (EX (low_visited_set: (Z -> Prop)) ,
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set_2 low_visited_set ) ”
  &&  “ (low_visited_set vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (low_visited_set)) ((@Monad.ret ( StateRelMonad.M  (Z -> Prop)) _ unit) (tt)) X_2 ) ”
  &&  (DFSAdjacencyMatrix2Darray.store_graph matrix g_2 rows_2 )
  **  (DFSAdjacencyMatrix2Darray.visited visited_2 g_2 low_visited_set ))
  -*
  (EX (bind_visited_set: (Z -> Prop)) ,
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set bind_visited_set ) ”
  &&  “ (bind_visited_set vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) B) ((@eq (Z -> Prop)) (bind_visited_set)) ((@applyf unit (@ StateRelMonad.M  (Z -> Prop) B)) (c) (tt)) X ) ”
  &&  (DFSAdjacencyMatrix2Darray.store_graph matrix g rows )
  **  (DFSAdjacencyMatrix2Darray.visited visited_2 g bind_visited_set )))
.

Definition dfs_adjacency_matrix_2Darray_low_level_spec_entail_high_level_spec :=
forall (g: G) (initial_visited_set: (Z -> Prop)) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) ,
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (DFSAdjacencyMatrix2Darray.empty_visited initial_visited_set ) ”
  &&  (DFSAdjacencyMatrix2Darray.graph matrix g )
  **  (DFSAdjacencyMatrix2Darray.visited visited_2 g initial_visited_set ))
|--
EX (g_2: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) ,
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g_2))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g_2 vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set)) (DFSAdjacencyMatrix2Darray.dfs_program (g_2) (vertex)) X ) ”
  &&  (DFSAdjacencyMatrix2Darray.store_graph matrix g_2 rows )
  **  (DFSAdjacencyMatrix2Darray.visited visited_2 g_2 visited_set ))
  **
  (  (EX (low_visited_set: (Z -> Prop)) ,
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set low_visited_set ) ”
  &&  “ (low_visited_set vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (low_visited_set)) ((@Monad.ret ( StateRelMonad.M  (Z -> Prop)) _ unit) (tt)) X ) ”
  &&  (DFSAdjacencyMatrix2Darray.store_graph matrix g_2 rows )
  **  (DFSAdjacencyMatrix2Darray.visited visited_2 g_2 low_visited_set ))
  -*
  (EX (high_visited_set: (Z -> Prop)) ,
  “ forall (v : Z), ((high_visited_set v ) -> (DFSAdjacencyMatrix2Darray.graph_reachable g vertex v )) ”
  &&  “ forall (v : Z), ((DFSAdjacencyMatrix2Darray.graph_reachable g vertex v ) -> (high_visited_set v )) ”
  &&  (DFSAdjacencyMatrix2Darray.graph matrix g )
  **  (DFSAdjacencyMatrix2Darray.visited visited_2 g high_visited_set )))
.

Module Type VC_Correct.

Include safeexec_Strategy_Correct.
Include int_ptr_array2_Strategy_Correct.

Axiom proof_of_dfs_adjacency_matrix_2Darray_safety_wit_1 : dfs_adjacency_matrix_2Darray_safety_wit_1.
Axiom proof_of_dfs_adjacency_matrix_2Darray_safety_wit_2 : dfs_adjacency_matrix_2Darray_safety_wit_2.
Axiom proof_of_dfs_adjacency_matrix_2Darray_safety_wit_3 : dfs_adjacency_matrix_2Darray_safety_wit_3.
Axiom proof_of_dfs_adjacency_matrix_2Darray_safety_wit_4 : dfs_adjacency_matrix_2Darray_safety_wit_4.
Axiom proof_of_dfs_adjacency_matrix_2Darray_safety_wit_5 : dfs_adjacency_matrix_2Darray_safety_wit_5.
Axiom proof_of_dfs_adjacency_matrix_2Darray_safety_wit_6 : dfs_adjacency_matrix_2Darray_safety_wit_6.
Axiom proof_of_dfs_adjacency_matrix_2Darray_entail_wit_1 : dfs_adjacency_matrix_2Darray_entail_wit_1.
Axiom proof_of_dfs_adjacency_matrix_2Darray_entail_wit_2 : dfs_adjacency_matrix_2Darray_entail_wit_2.
Axiom proof_of_dfs_adjacency_matrix_2Darray_entail_wit_3 : dfs_adjacency_matrix_2Darray_entail_wit_3.
Axiom proof_of_dfs_adjacency_matrix_2Darray_entail_wit_4 : dfs_adjacency_matrix_2Darray_entail_wit_4.
Axiom proof_of_dfs_adjacency_matrix_2Darray_entail_wit_5 : dfs_adjacency_matrix_2Darray_entail_wit_5.
Axiom proof_of_dfs_adjacency_matrix_2Darray_entail_wit_6_1 : dfs_adjacency_matrix_2Darray_entail_wit_6_1.
Axiom proof_of_dfs_adjacency_matrix_2Darray_entail_wit_6_2 : dfs_adjacency_matrix_2Darray_entail_wit_6_2.
Axiom proof_of_dfs_adjacency_matrix_2Darray_entail_wit_6_3 : dfs_adjacency_matrix_2Darray_entail_wit_6_3.
Axiom proof_of_dfs_adjacency_matrix_2Darray_entail_wit_7 : dfs_adjacency_matrix_2Darray_entail_wit_7.
Axiom proof_of_dfs_adjacency_matrix_2Darray_return_wit_1 : dfs_adjacency_matrix_2Darray_return_wit_1.
Axiom proof_of_dfs_adjacency_matrix_2Darray_partial_solve_wit_1 : dfs_adjacency_matrix_2Darray_partial_solve_wit_1.
Axiom proof_of_dfs_adjacency_matrix_2Darray_partial_solve_wit_2 : dfs_adjacency_matrix_2Darray_partial_solve_wit_2.
Axiom proof_of_dfs_adjacency_matrix_2Darray_partial_solve_wit_3 : dfs_adjacency_matrix_2Darray_partial_solve_wit_3.
Axiom proof_of_dfs_adjacency_matrix_2Darray_partial_solve_wit_4 : dfs_adjacency_matrix_2Darray_partial_solve_wit_4.
Axiom proof_of_dfs_adjacency_matrix_2Darray_low_level_spec_entail_bind_spec : dfs_adjacency_matrix_2Darray_low_level_spec_entail_bind_spec.
Axiom proof_of_dfs_adjacency_matrix_2Darray_low_level_spec_entail_high_level_spec : dfs_adjacency_matrix_2Darray_low_level_spec_entail_high_level_spec.

End VC_Correct.
