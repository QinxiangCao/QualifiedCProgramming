From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
From SimpleC.Verification Require Import SafeExecPrelude.
Require Import SimpleC.EE.QCP_demos_LLM.graph_matrix_lib.
Require Import Algorithms.DFS.DFS.
Require Import SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_lib.
Import ZSimpleGraph.
Local Open Scope sac.
From SimpleC.Verification Require Import safeexec_strategy_goal.
From SimpleC.Verification Require Import safeexec_strategy_proof.
From SimpleC.Verification Require Import array2_strategy_goal.
From SimpleC.Verification Require Import array2_strategy_proof.
From SimpleC.Verification Require Import int_ptr_array2_strategy_goal.
From SimpleC.Verification Require Import int_ptr_array2_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import graph_matrix_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import graph_matrix_strategy_proof.

Module Specs.
Module dfs_adjacency_matrix.
Definition low_level_spec : naive_C_Rules.Spec ([ * i32; i32;  * i32; i32], void)%ctype :=
  fun F =>
ALL (g: G),
ALL (rows: (@list (@list Z))),
ALL (visited_set: (Z -> Prop)),
ALL (X: (unit -> ((Z -> Prop) -> Prop))),
HoareFun ([ * i32; i32;  * i32; i32], void)%ctype
  (fun '((_ as matrix), ((_ as vertex_count_2), ((_ as visited_2), (_ as vertex)))) =>
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ ((vertex_count_2 * vertex_count_2 ) < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set)) (DFSAdjacencyMatrix.dfs_program (g) (vertex)) X ) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
  **  (DFSAdjacencyMatrix.visited visited_2 g visited_set )))
  (fun '((_ as matrix), ((_ as vertex_count_2), ((_ as visited_2), (_ as vertex)))) (_ : unit) =>
  (EX (low_visited_set: (Z -> Prop)) ,
  “ (DFSAdjacencyMatrix.visited_extension visited_set low_visited_set ) ”
  &&  “ (low_visited_set vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (low_visited_set)) ((@Monad.ret ( StateRelMonad.M  (Z -> Prop)) _ unit) (tt)) X ) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
  **  (DFSAdjacencyMatrix.visited visited_2 g low_visited_set )))
  F.
Definition bind_spec : naive_C_Rules.Spec ([ * i32; i32;  * i32; i32], void)%ctype :=
  fun F =>
ALL B : Type,
ALL (g: G),
ALL (rows: (@list (@list Z))),
ALL (visited_set: (Z -> Prop)),
ALL (c: (unit -> (@ StateRelMonad.M  (Z -> Prop) B))),
ALL (X: (B -> ((Z -> Prop) -> Prop))),
HoareFun ([ * i32; i32;  * i32; i32], void)%ctype
  (fun '((_ as matrix), ((_ as vertex_count_2), ((_ as visited_2), (_ as vertex)))) =>
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ ((vertex_count_2 * vertex_count_2 ) < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) B) ((@eq (Z -> Prop)) (visited_set)) ((@Monad.bind ( StateRelMonad.M  (Z -> Prop)) _ unit B) ((DFSAdjacencyMatrix.dfs_program (g) (vertex))) (c)) X ) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
  **  (DFSAdjacencyMatrix.visited visited_2 g visited_set )))
  (fun '((_ as matrix), ((_ as vertex_count_2), ((_ as visited_2), (_ as vertex)))) (_ : unit) =>
  (EX (bind_visited_set: (Z -> Prop)) ,
  “ (DFSAdjacencyMatrix.visited_extension visited_set bind_visited_set ) ”
  &&  “ (bind_visited_set vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) B) ((@eq (Z -> Prop)) (bind_visited_set)) ((@applyf unit (@ StateRelMonad.M  (Z -> Prop) B)) (c) (tt)) X ) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
  **  (DFSAdjacencyMatrix.visited visited_2 g bind_visited_set )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([ * i32; i32;  * i32; i32], void)%ctype :=
  fun F =>
ALL (g: G),
ALL (initial_visited_set: (Z -> Prop)),
HoareFun ([ * i32; i32;  * i32; i32], void)%ctype
  (fun '((_ as matrix), ((_ as vertex_count_2), ((_ as visited_2), (_ as vertex)))) =>
  (EX (rows: (@list (@list Z))) ,
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ ((vertex_count_2 * vertex_count_2 ) < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (DFSAdjacencyMatrix.empty_visited initial_visited_set ) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
  **  (DFSAdjacencyMatrix.visited visited_2 g initial_visited_set )))
  (fun '((_ as matrix), ((_ as vertex_count_2), ((_ as visited_2), (_ as vertex)))) (_ : unit) =>
  (EX (high_visited_set: (Z -> Prop))  (rows_2: (@list (@list Z))) ,
  “ forall (v : Z), ((high_visited_set v ) -> (DFSAdjacencyMatrix.graph_reachable g vertex v )) ”
  &&  “ forall (v : Z), ((DFSAdjacencyMatrix.graph_reachable g vertex v ) -> (high_visited_set v )) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows_2 )
  **  (DFSAdjacencyMatrix.visited visited_2 g high_visited_set )))
  F.
End dfs_adjacency_matrix.
End Specs.

Module FnPtrSpec.
Module dfs_adjacency_matrix.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "dfs_adjacency_matrix" ) ) Specs.dfs_adjacency_matrix.low_level_spec.
Definition bind_spec : Assertion :=
  func_ptr_spec ( &( "dfs_adjacency_matrix" ) ) Specs.dfs_adjacency_matrix.bind_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "dfs_adjacency_matrix" ) ) Specs.dfs_adjacency_matrix.high_level_spec.
End dfs_adjacency_matrix.
End FnPtrSpec.

(*----- Function dfs_adjacency_matrix -----*)

Definition dfs_adjacency_matrix_safety_wit_1 :=
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (values: (@list Z))  (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : (0 < vertex_count_2)) (PreH3 : ((vertex_count_2 * vertex_count_2 ) < INT_MAX)) (PreH4 : (0 <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : (ZSimpleGraph.vertex_valid g vertex )) (PreH7 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set)) (DFSAdjacencyMatrix.dfs_program (g) (vertex)) X )) (PreH8 : (ZSimpleGraph.visited_values g values visited_set )),
  ((( &( "matrix" ) )) # Ptr  |-> matrix)
  **  ((( &( "visited" ) )) # Ptr  |-> visited_2)
  **  ((( &( "vertex_count" ) )) # Int  |-> vertex_count_2)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
  **  (IntArray.full visited_2 vertex_count_2 values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition dfs_adjacency_matrix_safety_wit_2 :=
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (values: (@list Z))  (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : (0 < vertex_count_2)) (PreH3 : ((vertex_count_2 * vertex_count_2 ) < INT_MAX)) (PreH4 : (0 <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : (ZSimpleGraph.vertex_valid g vertex )) (PreH7 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set)) (DFSAdjacencyMatrix.dfs_program (g) (vertex)) X )) (PreH8 : (ZSimpleGraph.visited_values g values visited_set )),
  ((( &( "neighbor" ) )) # Int  |->_)
  **  (IntArray.full visited_2 vertex_count_2 ((@replace_Znth Z) (vertex) (1) (values)) )
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix)
  **  ((( &( "visited" ) )) # Ptr  |-> visited_2)
  **  ((( &( "vertex_count" ) )) # Int  |-> vertex_count_2)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dfs_adjacency_matrix_safety_wit_3 :=
(
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (visited_set1: (Z -> Prop)) (values1: (@list Z)) (neighbor: Z)  (PreH1 : (neighbor < vertex_count_2)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : (0 < vertex_count_2)) (PreH4 : ((vertex_count_2 * vertex_count_2 ) < INT_MAX)) (PreH5 : (0 <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex )) (PreH8 : (0 <= neighbor)) (PreH9 : (neighbor <= vertex_count_2)) (PreH10 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1 )) (PreH11 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1 )) (PreH12 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X )) (PreH13 : (ZSimpleGraph.visited_values g values1 visited_set1 )),
  ((( &( "matrix" ) )) # Ptr  |-> matrix)
  **  ((( &( "visited" ) )) # Ptr  |-> visited_2)
  **  ((( &( "vertex_count" ) )) # Int  |-> vertex_count_2)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "neighbor" ) )) # Int  |-> neighbor)
  **  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
  **  (IntArray.full visited_2 vertex_count_2 values1 )
|--
  “ (((vertex * vertex_count_2 ) + neighbor ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((vertex * vertex_count_2 ) + neighbor )) ”
) \/
(
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (visited_set1: (Z -> Prop)) (values1: (@list Z)) (neighbor: Z)  (PreH1 : (neighbor < vertex_count_2)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : (0 < vertex_count_2)) (PreH4 : ((vertex_count_2 * vertex_count_2 ) < INT_MAX)) (PreH5 : (0 <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex )) (PreH8 : (0 <= neighbor)) (PreH9 : (neighbor <= vertex_count_2)) (PreH10 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1 )) (PreH11 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1 )) (PreH12 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X )) (PreH13 : (ZSimpleGraph.visited_values g values1 visited_set1 )),
  ((( &( "matrix" ) )) # Ptr  |-> matrix)
  **  ((( &( "visited" ) )) # Ptr  |-> visited_2)
  **  ((( &( "vertex_count" ) )) # Int  |-> vertex_count_2)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "neighbor" ) )) # Int  |-> neighbor)
  **  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
  **  (IntArray.full visited_2 vertex_count_2 values1 )
|--
  “ (((vertex * vertex_count_2 ) + neighbor ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((vertex * vertex_count_2 ) + neighbor )) ”
).

Definition dfs_adjacency_matrix_safety_wit_3_split_goal_1 :=
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (visited_set1: (Z -> Prop)) (values1: (@list Z)) (neighbor: Z)  (PreH1 : (neighbor < vertex_count_2)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : (0 < vertex_count_2)) (PreH4 : ((vertex_count_2 * vertex_count_2 ) < INT_MAX)) (PreH5 : (0 <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex )) (PreH8 : (0 <= neighbor)) (PreH9 : (neighbor <= vertex_count_2)) (PreH10 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1 )) (PreH11 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1 )) (PreH12 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X )) (PreH13 : (ZSimpleGraph.visited_values g values1 visited_set1 )),
  ((( &( "matrix" ) )) # Ptr  |-> matrix)
  **  ((( &( "visited" ) )) # Ptr  |-> visited_2)
  **  ((( &( "vertex_count" ) )) # Int  |-> vertex_count_2)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "neighbor" ) )) # Int  |-> neighbor)
  **  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
  **  (IntArray.full visited_2 vertex_count_2 values1 )
|--
  “ (((vertex * vertex_count_2 ) + neighbor ) <= INT_MAX) ”
.

Definition dfs_adjacency_matrix_safety_wit_3_split_goal_2 :=
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (visited_set1: (Z -> Prop)) (values1: (@list Z)) (neighbor: Z)  (PreH1 : (neighbor < vertex_count_2)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : (0 < vertex_count_2)) (PreH4 : ((vertex_count_2 * vertex_count_2 ) < INT_MAX)) (PreH5 : (0 <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex )) (PreH8 : (0 <= neighbor)) (PreH9 : (neighbor <= vertex_count_2)) (PreH10 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1 )) (PreH11 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1 )) (PreH12 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X )) (PreH13 : (ZSimpleGraph.visited_values g values1 visited_set1 )),
  ((( &( "matrix" ) )) # Ptr  |-> matrix)
  **  ((( &( "visited" ) )) # Ptr  |-> visited_2)
  **  ((( &( "vertex_count" ) )) # Int  |-> vertex_count_2)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "neighbor" ) )) # Int  |-> neighbor)
  **  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
  **  (IntArray.full visited_2 vertex_count_2 values1 )
|--
  “ ((INT_MIN) <= ((vertex * vertex_count_2 ) + neighbor )) ”
.

Definition dfs_adjacency_matrix_safety_wit_4 :=
(
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (visited_set1: (Z -> Prop)) (values1: (@list Z)) (neighbor: Z)  (PreH1 : (neighbor < vertex_count_2)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : (0 < vertex_count_2)) (PreH4 : ((vertex_count_2 * vertex_count_2 ) < INT_MAX)) (PreH5 : (0 <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex )) (PreH8 : (0 <= neighbor)) (PreH9 : (neighbor <= vertex_count_2)) (PreH10 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1 )) (PreH11 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1 )) (PreH12 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X )) (PreH13 : (ZSimpleGraph.visited_values g values1 visited_set1 )),
  ((( &( "matrix" ) )) # Ptr  |-> matrix)
  **  ((( &( "visited" ) )) # Ptr  |-> visited_2)
  **  ((( &( "vertex_count" ) )) # Int  |-> vertex_count_2)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "neighbor" ) )) # Int  |-> neighbor)
  **  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
  **  (IntArray.full visited_2 vertex_count_2 values1 )
|--
  “ ((vertex * vertex_count_2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (vertex * vertex_count_2 )) ”
) \/
(
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (visited_set1: (Z -> Prop)) (values1: (@list Z)) (neighbor: Z)  (PreH1 : (neighbor < vertex_count_2)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : (0 < vertex_count_2)) (PreH4 : ((vertex_count_2 * vertex_count_2 ) < INT_MAX)) (PreH5 : (0 <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex )) (PreH8 : (0 <= neighbor)) (PreH9 : (neighbor <= vertex_count_2)) (PreH10 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1 )) (PreH11 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1 )) (PreH12 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X )) (PreH13 : (ZSimpleGraph.visited_values g values1 visited_set1 )),
  ((( &( "matrix" ) )) # Ptr  |-> matrix)
  **  ((( &( "visited" ) )) # Ptr  |-> visited_2)
  **  ((( &( "vertex_count" ) )) # Int  |-> vertex_count_2)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "neighbor" ) )) # Int  |-> neighbor)
  **  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
  **  (IntArray.full visited_2 vertex_count_2 values1 )
|--
  “ ((vertex * vertex_count_2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (vertex * vertex_count_2 )) ”
).

Definition dfs_adjacency_matrix_safety_wit_4_split_goal_1 :=
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (visited_set1: (Z -> Prop)) (values1: (@list Z)) (neighbor: Z)  (PreH1 : (neighbor < vertex_count_2)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : (0 < vertex_count_2)) (PreH4 : ((vertex_count_2 * vertex_count_2 ) < INT_MAX)) (PreH5 : (0 <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex )) (PreH8 : (0 <= neighbor)) (PreH9 : (neighbor <= vertex_count_2)) (PreH10 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1 )) (PreH11 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1 )) (PreH12 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X )) (PreH13 : (ZSimpleGraph.visited_values g values1 visited_set1 )),
  ((( &( "matrix" ) )) # Ptr  |-> matrix)
  **  ((( &( "visited" ) )) # Ptr  |-> visited_2)
  **  ((( &( "vertex_count" ) )) # Int  |-> vertex_count_2)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "neighbor" ) )) # Int  |-> neighbor)
  **  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
  **  (IntArray.full visited_2 vertex_count_2 values1 )
|--
  “ ((vertex * vertex_count_2 ) <= INT_MAX) ”
.

Definition dfs_adjacency_matrix_safety_wit_4_split_goal_2 :=
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (visited_set1: (Z -> Prop)) (values1: (@list Z)) (neighbor: Z)  (PreH1 : (neighbor < vertex_count_2)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : (0 < vertex_count_2)) (PreH4 : ((vertex_count_2 * vertex_count_2 ) < INT_MAX)) (PreH5 : (0 <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex )) (PreH8 : (0 <= neighbor)) (PreH9 : (neighbor <= vertex_count_2)) (PreH10 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1 )) (PreH11 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1 )) (PreH12 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X )) (PreH13 : (ZSimpleGraph.visited_values g values1 visited_set1 )),
  ((( &( "matrix" ) )) # Ptr  |-> matrix)
  **  ((( &( "visited" ) )) # Ptr  |-> visited_2)
  **  ((( &( "vertex_count" ) )) # Int  |-> vertex_count_2)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "neighbor" ) )) # Int  |-> neighbor)
  **  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
  **  (IntArray.full visited_2 vertex_count_2 values1 )
|--
  “ ((INT_MIN) <= (vertex * vertex_count_2 )) ”
.

Definition dfs_adjacency_matrix_safety_wit_5 :=
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (visited_set1: (Z -> Prop)) (values1: (@list Z)) (neighbor: Z)  `(Inhabited (@list Z)) (PreH1 : (DFSAdjacencyMatrix.adjacency_matrix_model g rows )) (PreH2 : (neighbor < vertex_count_2)) (PreH3 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH4 : (0 < vertex_count_2)) (PreH5 : ((vertex_count_2 * vertex_count_2 ) < INT_MAX)) (PreH6 : (0 <= vertex)) (PreH7 : (vertex < vertex_count_2)) (PreH8 : (ZSimpleGraph.vertex_valid g vertex )) (PreH9 : (0 <= neighbor)) (PreH10 : (neighbor <= vertex_count_2)) (PreH11 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1 )) (PreH12 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1 )) (PreH13 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X )) (PreH14 : (ZSimpleGraph.visited_values g values1 visited_set1 )),
  (((matrix + (((vertex * vertex_count_2 ) + neighbor ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (neighbor) ((Znth vertex rows inhabitant)) (0)))
  **  (IntArray.missing_i (matrix + ((vertex * vertex_count_2 ) * sizeof(INT))) neighbor 0 vertex_count_2 (Znth vertex rows inhabitant) )
  **  (IntArray2.missing_i matrix vertex 0 vertex_count_2 vertex_count_2 rows )
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix)
  **  ((( &( "visited" ) )) # Ptr  |-> visited_2)
  **  ((( &( "vertex_count" ) )) # Int  |-> vertex_count_2)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "neighbor" ) )) # Int  |-> neighbor)
  **  (IntArray.full visited_2 vertex_count_2 values1 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dfs_adjacency_matrix_safety_wit_6 :=
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (visited_set1: (Z -> Prop)) (values1: (@list Z)) (neighbor: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (neighbor) ((Znth vertex rows inhabitant)) (0)) <> 0)) (PreH2 : (DFSAdjacencyMatrix.adjacency_matrix_model g rows )) (PreH3 : (neighbor < vertex_count_2)) (PreH4 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH5 : (0 < vertex_count_2)) (PreH6 : ((vertex_count_2 * vertex_count_2 ) < INT_MAX)) (PreH7 : (0 <= vertex)) (PreH8 : (vertex < vertex_count_2)) (PreH9 : (ZSimpleGraph.vertex_valid g vertex )) (PreH10 : (0 <= neighbor)) (PreH11 : (neighbor <= vertex_count_2)) (PreH12 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1 )) (PreH13 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1 )) (PreH14 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X )) (PreH15 : (ZSimpleGraph.visited_values g values1 visited_set1 )),
  (IntArray.full visited_2 vertex_count_2 values1 )
  **  (((matrix + (((vertex * vertex_count_2 ) + neighbor ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (neighbor) ((Znth vertex rows inhabitant)) (0)))
  **  (IntArray.missing_i (matrix + ((vertex * vertex_count_2 ) * sizeof(INT))) neighbor 0 vertex_count_2 (Znth vertex rows inhabitant) )
  **  (IntArray2.missing_i matrix vertex 0 vertex_count_2 vertex_count_2 rows )
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix)
  **  ((( &( "visited" ) )) # Ptr  |-> visited_2)
  **  ((( &( "vertex_count" ) )) # Int  |-> vertex_count_2)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "neighbor" ) )) # Int  |-> neighbor)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dfs_adjacency_matrix_safety_wit_7 :=
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (visited_set2: (Z -> Prop)) (values2: (@list Z)) (neighbor: Z)  (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : (0 < vertex_count_2)) (PreH3 : ((vertex_count_2 * vertex_count_2 ) < INT_MAX)) (PreH4 : (0 <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : (0 <= neighbor)) (PreH7 : (neighbor < vertex_count_2)) (PreH8 : (ZSimpleGraph.vertex_valid g vertex )) (PreH9 : (DFSAdjacencyMatrix.processed_neighbors g vertex (neighbor + 1 ) visited_set2 )) (PreH10 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set2 )) (PreH11 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set2)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X )) (PreH12 : (ZSimpleGraph.visited_values g values2 visited_set2 )),
  ((( &( "matrix" ) )) # Ptr  |-> matrix)
  **  ((( &( "visited" ) )) # Ptr  |-> visited_2)
  **  ((( &( "vertex_count" ) )) # Int  |-> vertex_count_2)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "neighbor" ) )) # Int  |-> neighbor)
  **  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
  **  (IntArray.full visited_2 vertex_count_2 values2 )
|--
  “ ((neighbor + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (neighbor + 1 )) ”
.

Definition dfs_adjacency_matrix_safety_wit_8 :=
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (visited_set2: (Z -> Prop)) (values2: (@list Z)) (neighbor: Z)  (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : (0 < vertex_count_2)) (PreH3 : ((vertex_count_2 * vertex_count_2 ) < INT_MAX)) (PreH4 : (0 <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : (0 <= neighbor)) (PreH7 : (neighbor < vertex_count_2)) (PreH8 : (ZSimpleGraph.vertex_valid g vertex )) (PreH9 : (DFSAdjacencyMatrix.processed_neighbors g vertex (neighbor + 1 ) visited_set2 )) (PreH10 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set2 )) (PreH11 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set2)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X )) (PreH12 : (ZSimpleGraph.visited_values g values2 visited_set2 )),
  ((( &( "matrix" ) )) # Ptr  |-> matrix)
  **  ((( &( "visited" ) )) # Ptr  |-> visited_2)
  **  ((( &( "vertex_count" ) )) # Int  |-> vertex_count_2)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "neighbor" ) )) # Int  |-> neighbor)
  **  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
  **  (IntArray.full visited_2 vertex_count_2 values2 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition dfs_adjacency_matrix_entail_wit_1 :=
(
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z)  (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : (0 < vertex_count_2)) (PreH3 : ((vertex_count_2 * vertex_count_2 ) < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex )) (PreH5 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set)) (DFSAdjacencyMatrix.dfs_program (g) (vertex)) X )),
  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
  **  (DFSAdjacencyMatrix.visited visited_2 g visited_set )
|--
  EX (values: (@list Z)) ,
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ ((vertex_count_2 * vertex_count_2 ) < INT_MAX) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set)) (DFSAdjacencyMatrix.dfs_program (g) (vertex)) X ) ”
  &&  “ (ZSimpleGraph.visited_values g values visited_set ) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
  **  (IntArray.full visited_2 vertex_count_2 values )
) \/
(
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z)  (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : (0 < vertex_count_2)) (PreH3 : ((vertex_count_2 * vertex_count_2 ) < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex )) (PreH5 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set)) (DFSAdjacencyMatrix.dfs_program (g) (vertex)) X )),
  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
  **  (DFSAdjacencyMatrix.visited visited_2 g visited_set )
|--
  EX (values: (@list Z)) ,
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ ((vertex_count_2 * vertex_count_2 ) < INT_MAX) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set)) (DFSAdjacencyMatrix.dfs_program (g) (vertex)) X ) ”
  &&  “ (ZSimpleGraph.visited_values g values visited_set ) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
  **  (IntArray.full visited_2 vertex_count_2 values )
).

Definition dfs_adjacency_matrix_entail_wit_2 :=
(
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (values: (@list Z))  (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : (0 < vertex_count_2)) (PreH3 : ((vertex_count_2 * vertex_count_2 ) < INT_MAX)) (PreH4 : (0 <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : (ZSimpleGraph.vertex_valid g vertex )) (PreH7 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set)) (DFSAdjacencyMatrix.dfs_program (g) (vertex)) X )) (PreH8 : (ZSimpleGraph.visited_values g values visited_set )),
  (IntArray.full visited_2 vertex_count_2 ((@replace_Znth Z) (vertex) (1) (values)) )
  **  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
|--
  EX (visited_set1: (Z -> Prop))  (values1: (@list Z)) ,
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ ((vertex_count_2 * vertex_count_2 ) < INT_MAX) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= vertex_count_2) ”
  &&  “ (DFSAdjacencyMatrix.processed_neighbors g vertex 0 visited_set1 ) ”
  &&  “ (DFSAdjacencyMatrix.visited_extension visited_set visited_set1 ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X ) ”
  &&  “ (ZSimpleGraph.visited_values g values1 visited_set1 ) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
  **  (IntArray.full visited_2 vertex_count_2 values1 )
) \/
(
forall (g: G) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (vertex_count_2: Z) (vertex: Z) (values: (@list Z))  (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : (0 < vertex_count_2)) (PreH3 : ((vertex_count_2 * vertex_count_2 ) < INT_MAX)) (PreH4 : (0 <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : (ZSimpleGraph.vertex_valid g vertex )) (PreH7 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set)) (DFSAdjacencyMatrix.dfs_program (g) (vertex)) X )) (PreH8 : (ZSimpleGraph.visited_values g values visited_set )),
  TT && emp 
|--
  EX (visited_set1: (Z -> Prop)) ,
  “ (0 <= 0) ”
  &&  “ (0 <= (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (DFSAdjacencyMatrix.processed_neighbors g vertex 0 visited_set1 ) ”
  &&  “ (DFSAdjacencyMatrix.visited_extension visited_set visited_set1 ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X ) ”
  &&  “ (ZSimpleGraph.visited_values g ((@replace_Znth Z) (vertex) (1) (values)) visited_set1 ) ”
  &&  emp
).

Definition dfs_adjacency_matrix_entail_wit_3 :=
(
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (visited_set1: (Z -> Prop)) (values1: (@list Z)) (neighbor: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth neighbor values1 0) = 0)) (PreH2 : (((@Znth Z) (neighbor) ((Znth vertex rows inhabitant)) (0)) <> 0)) (PreH3 : (DFSAdjacencyMatrix.adjacency_matrix_model g rows )) (PreH4 : (neighbor < vertex_count_2)) (PreH5 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH6 : (0 < vertex_count_2)) (PreH7 : ((vertex_count_2 * vertex_count_2 ) < INT_MAX)) (PreH8 : (0 <= vertex)) (PreH9 : (vertex < vertex_count_2)) (PreH10 : (ZSimpleGraph.vertex_valid g vertex )) (PreH11 : (0 <= neighbor)) (PreH12 : (neighbor <= vertex_count_2)) (PreH13 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1 )) (PreH14 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1 )) (PreH15 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X )) (PreH16 : (ZSimpleGraph.visited_values g values1 visited_set1 )),
  (IntArray.full visited_2 vertex_count_2 values1 )
  **  (((matrix + (((vertex * vertex_count_2 ) + neighbor ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (neighbor) ((Znth vertex rows inhabitant)) (0)))
  **  (IntArray.missing_i (matrix + ((vertex * vertex_count_2 ) * sizeof(INT))) neighbor 0 vertex_count_2 (Znth vertex rows inhabitant) )
  **  (IntArray2.missing_i matrix vertex 0 vertex_count_2 vertex_count_2 rows )
|--
  EX (call_visited_set: (Z -> Prop)) ,
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ ((vertex_count_2 * vertex_count_2 ) < INT_MAX) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (0 <= neighbor) ”
  &&  “ (neighbor < vertex_count_2) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (ZSimpleGraph.vertex_valid g neighbor ) ”
  &&  “ (ZSimpleGraph.graph_step g vertex neighbor ) ”
  &&  “ ~((call_visited_set neighbor )) ”
  &&  “ (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor call_visited_set ) ”
  &&  “ (DFSAdjacencyMatrix.visited_extension visited_set call_visited_set ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (call_visited_set)) ((@Monad.bind ( StateRelMonad.M  (Z -> Prop)) _ unit unit) ((DFSAdjacencyMatrix.dfs_program (g) (neighbor))) ((DFSAdjacencyMatrix.dfs_continue (g) (vertex)))) X ) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
  **  (DFSAdjacencyMatrix.visited visited_2 g call_visited_set )
) \/
(
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (visited_set1: (Z -> Prop)) (values1: (@list Z)) (neighbor: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (neighbor) ((Znth vertex rows inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (neighbor) ((Znth vertex rows inhabitant)) (0)) >= INT_MIN)) (PreH3 : ((Znth neighbor values1 0) = 0)) (PreH4 : (((@Znth Z) (neighbor) ((Znth vertex rows inhabitant)) (0)) <> 0)) (PreH5 : (DFSAdjacencyMatrix.adjacency_matrix_model g rows )) (PreH6 : (neighbor < vertex_count_2)) (PreH7 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH8 : (0 < vertex_count_2)) (PreH9 : ((vertex_count_2 * vertex_count_2 ) < INT_MAX)) (PreH10 : (0 <= vertex)) (PreH11 : (vertex < vertex_count_2)) (PreH12 : (ZSimpleGraph.vertex_valid g vertex )) (PreH13 : (0 <= neighbor)) (PreH14 : (neighbor <= vertex_count_2)) (PreH15 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1 )) (PreH16 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1 )) (PreH17 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X )) (PreH18 : (ZSimpleGraph.visited_values g values1 visited_set1 )),
  (IntArray.full visited_2 vertex_count_2 values1 )
  **  (((matrix + (((vertex * vertex_count_2 ) + neighbor ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (neighbor) ((Znth vertex rows inhabitant)) (0)))
  **  (IntArray.missing_i (matrix + ((vertex * vertex_count_2 ) * sizeof(INT))) neighbor 0 vertex_count_2 (Znth vertex rows inhabitant) )
  **  (IntArray2.missing_i matrix vertex 0 vertex_count_2 vertex_count_2 rows )
|--
  EX (call_visited_set: (Z -> Prop)) ,
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ ((vertex_count_2 * vertex_count_2 ) < INT_MAX) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (0 <= neighbor) ”
  &&  “ (neighbor < vertex_count_2) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (ZSimpleGraph.vertex_valid g neighbor ) ”
  &&  “ (ZSimpleGraph.graph_step g vertex neighbor ) ”
  &&  “ ~((call_visited_set neighbor )) ”
  &&  “ (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor call_visited_set ) ”
  &&  “ (DFSAdjacencyMatrix.visited_extension visited_set call_visited_set ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (call_visited_set)) ((@Monad.bind ( StateRelMonad.M  (Z -> Prop)) _ unit unit) ((DFSAdjacencyMatrix.dfs_program (g) (neighbor))) ((DFSAdjacencyMatrix.dfs_continue (g) (vertex)))) X ) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
  **  (DFSAdjacencyMatrix.visited visited_2 g call_visited_set )
).

Definition dfs_adjacency_matrix_entail_wit_4_1 :=
(
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (call_visited_set: (Z -> Prop)) (neighbor: Z) (bind_visited_set: (Z -> Prop))  (PreH1 : (DFSAdjacencyMatrix.visited_extension call_visited_set bind_visited_set )) (PreH2 : (bind_visited_set neighbor )) (PreH3 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (bind_visited_set)) ((@applyf unit (@ StateRelMonad.M  (Z -> Prop) unit)) ((DFSAdjacencyMatrix.dfs_continue (g) (vertex))) (tt)) X )) (PreH4 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH5 : (0 < vertex_count_2)) (PreH6 : ((vertex_count_2 * vertex_count_2 ) < INT_MAX)) (PreH7 : (0 <= vertex)) (PreH8 : (vertex < vertex_count_2)) (PreH9 : (0 <= neighbor)) (PreH10 : (neighbor < vertex_count_2)) (PreH11 : (ZSimpleGraph.vertex_valid g vertex )) (PreH12 : (ZSimpleGraph.vertex_valid g neighbor )) (PreH13 : (ZSimpleGraph.graph_step g vertex neighbor )) (PreH14 : ~((call_visited_set neighbor ))) (PreH15 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor call_visited_set )) (PreH16 : (DFSAdjacencyMatrix.visited_extension visited_set call_visited_set )),
  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
  **  (DFSAdjacencyMatrix.visited visited_2 g bind_visited_set )
|--
  EX (visited_set2: (Z -> Prop))  (values2: (@list Z)) ,
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ ((vertex_count_2 * vertex_count_2 ) < INT_MAX) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (0 <= neighbor) ”
  &&  “ (neighbor < vertex_count_2) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (DFSAdjacencyMatrix.processed_neighbors g vertex (neighbor + 1 ) visited_set2 ) ”
  &&  “ (DFSAdjacencyMatrix.visited_extension visited_set visited_set2 ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set2)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X ) ”
  &&  “ (ZSimpleGraph.visited_values g values2 visited_set2 ) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
  **  (IntArray.full visited_2 vertex_count_2 values2 )
) \/
(
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (call_visited_set: (Z -> Prop)) (neighbor: Z) (bind_visited_set: (Z -> Prop))  (PreH1 : (DFSAdjacencyMatrix.visited_extension call_visited_set bind_visited_set )) (PreH2 : (bind_visited_set neighbor )) (PreH3 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (bind_visited_set)) ((@applyf unit (@ StateRelMonad.M  (Z -> Prop) unit)) ((DFSAdjacencyMatrix.dfs_continue (g) (vertex))) (tt)) X )) (PreH4 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH5 : (0 < vertex_count_2)) (PreH6 : ((vertex_count_2 * vertex_count_2 ) < INT_MAX)) (PreH7 : (0 <= vertex)) (PreH8 : (vertex < vertex_count_2)) (PreH9 : (0 <= neighbor)) (PreH10 : (neighbor < vertex_count_2)) (PreH11 : (ZSimpleGraph.vertex_valid g vertex )) (PreH12 : (ZSimpleGraph.vertex_valid g neighbor )) (PreH13 : (ZSimpleGraph.graph_step g vertex neighbor )) (PreH14 : ~((call_visited_set neighbor ))) (PreH15 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor call_visited_set )) (PreH16 : (DFSAdjacencyMatrix.visited_extension visited_set call_visited_set )),
  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
  **  (DFSAdjacencyMatrix.visited visited_2 g bind_visited_set )
|--
  EX (visited_set2: (Z -> Prop))  (values2: (@list Z)) ,
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ ((vertex_count_2 * vertex_count_2 ) < INT_MAX) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (0 <= neighbor) ”
  &&  “ (neighbor < vertex_count_2) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (DFSAdjacencyMatrix.processed_neighbors g vertex (neighbor + 1 ) visited_set2 ) ”
  &&  “ (DFSAdjacencyMatrix.visited_extension visited_set visited_set2 ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set2)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X ) ”
  &&  “ (ZSimpleGraph.visited_values g values2 visited_set2 ) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
  **  (IntArray.full visited_2 vertex_count_2 values2 )
).

Definition dfs_adjacency_matrix_entail_wit_4_2 :=
(
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (visited_set1: (Z -> Prop)) (values1: (@list Z)) (neighbor: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (neighbor) ((Znth vertex rows inhabitant)) (0)) = 0)) (PreH2 : (DFSAdjacencyMatrix.adjacency_matrix_model g rows )) (PreH3 : (neighbor < vertex_count_2)) (PreH4 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH5 : (0 < vertex_count_2)) (PreH6 : ((vertex_count_2 * vertex_count_2 ) < INT_MAX)) (PreH7 : (0 <= vertex)) (PreH8 : (vertex < vertex_count_2)) (PreH9 : (ZSimpleGraph.vertex_valid g vertex )) (PreH10 : (0 <= neighbor)) (PreH11 : (neighbor <= vertex_count_2)) (PreH12 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1 )) (PreH13 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1 )) (PreH14 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X )) (PreH15 : (ZSimpleGraph.visited_values g values1 visited_set1 )),
  (((matrix + (((vertex * vertex_count_2 ) + neighbor ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (neighbor) ((Znth vertex rows inhabitant)) (0)))
  **  (IntArray.missing_i (matrix + ((vertex * vertex_count_2 ) * sizeof(INT))) neighbor 0 vertex_count_2 (Znth vertex rows inhabitant) )
  **  (IntArray2.missing_i matrix vertex 0 vertex_count_2 vertex_count_2 rows )
  **  (IntArray.full visited_2 vertex_count_2 values1 )
|--
  EX (visited_set2: (Z -> Prop))  (values2: (@list Z)) ,
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ ((vertex_count_2 * vertex_count_2 ) < INT_MAX) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (0 <= neighbor) ”
  &&  “ (neighbor < vertex_count_2) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (DFSAdjacencyMatrix.processed_neighbors g vertex (neighbor + 1 ) visited_set2 ) ”
  &&  “ (DFSAdjacencyMatrix.visited_extension visited_set visited_set2 ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set2)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X ) ”
  &&  “ (ZSimpleGraph.visited_values g values2 visited_set2 ) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
  **  (IntArray.full visited_2 vertex_count_2 values2 )
) \/
(
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (vertex: Z) (visited_set1: (Z -> Prop)) (values1: (@list Z)) (neighbor: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (neighbor) ((Znth vertex rows inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (neighbor) ((Znth vertex rows inhabitant)) (0)) >= INT_MIN)) (PreH3 : (((@Znth Z) (neighbor) ((Znth vertex rows inhabitant)) (0)) = 0)) (PreH4 : (DFSAdjacencyMatrix.adjacency_matrix_model g rows )) (PreH5 : (neighbor < vertex_count_2)) (PreH6 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH7 : (0 < vertex_count_2)) (PreH8 : ((vertex_count_2 * vertex_count_2 ) < INT_MAX)) (PreH9 : (0 <= vertex)) (PreH10 : (vertex < vertex_count_2)) (PreH11 : (ZSimpleGraph.vertex_valid g vertex )) (PreH12 : (0 <= neighbor)) (PreH13 : (neighbor <= vertex_count_2)) (PreH14 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1 )) (PreH15 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1 )) (PreH16 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X )) (PreH17 : (ZSimpleGraph.visited_values g values1 visited_set1 )),
  (((matrix + (((vertex * vertex_count_2 ) + neighbor ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (neighbor) ((Znth vertex rows inhabitant)) (0)))
  **  (IntArray.missing_i (matrix + ((vertex * vertex_count_2 ) * sizeof(INT))) neighbor 0 vertex_count_2 (Znth vertex rows inhabitant) )
  **  (IntArray2.missing_i matrix vertex 0 vertex_count_2 vertex_count_2 rows )
|--
  EX (visited_set2: (Z -> Prop)) ,
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ ((vertex_count_2 * vertex_count_2 ) < INT_MAX) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (0 <= neighbor) ”
  &&  “ (neighbor < vertex_count_2) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (DFSAdjacencyMatrix.processed_neighbors g vertex (neighbor + 1 ) visited_set2 ) ”
  &&  “ (DFSAdjacencyMatrix.visited_extension visited_set visited_set2 ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set2)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X ) ”
  &&  “ (ZSimpleGraph.visited_values g values1 visited_set2 ) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
).

Definition dfs_adjacency_matrix_entail_wit_4_3 :=
(
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (visited_set1: (Z -> Prop)) (values1: (@list Z)) (neighbor: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth neighbor values1 0) <> 0)) (PreH2 : (((@Znth Z) (neighbor) ((Znth vertex rows inhabitant)) (0)) <> 0)) (PreH3 : (DFSAdjacencyMatrix.adjacency_matrix_model g rows )) (PreH4 : (neighbor < vertex_count_2)) (PreH5 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH6 : (0 < vertex_count_2)) (PreH7 : ((vertex_count_2 * vertex_count_2 ) < INT_MAX)) (PreH8 : (0 <= vertex)) (PreH9 : (vertex < vertex_count_2)) (PreH10 : (ZSimpleGraph.vertex_valid g vertex )) (PreH11 : (0 <= neighbor)) (PreH12 : (neighbor <= vertex_count_2)) (PreH13 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1 )) (PreH14 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1 )) (PreH15 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X )) (PreH16 : (ZSimpleGraph.visited_values g values1 visited_set1 )),
  (IntArray.full visited_2 vertex_count_2 values1 )
  **  (((matrix + (((vertex * vertex_count_2 ) + neighbor ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (neighbor) ((Znth vertex rows inhabitant)) (0)))
  **  (IntArray.missing_i (matrix + ((vertex * vertex_count_2 ) * sizeof(INT))) neighbor 0 vertex_count_2 (Znth vertex rows inhabitant) )
  **  (IntArray2.missing_i matrix vertex 0 vertex_count_2 vertex_count_2 rows )
|--
  EX (visited_set2: (Z -> Prop))  (values2: (@list Z)) ,
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ ((vertex_count_2 * vertex_count_2 ) < INT_MAX) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (0 <= neighbor) ”
  &&  “ (neighbor < vertex_count_2) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (DFSAdjacencyMatrix.processed_neighbors g vertex (neighbor + 1 ) visited_set2 ) ”
  &&  “ (DFSAdjacencyMatrix.visited_extension visited_set visited_set2 ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set2)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X ) ”
  &&  “ (ZSimpleGraph.visited_values g values2 visited_set2 ) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
  **  (IntArray.full visited_2 vertex_count_2 values2 )
) \/
(
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (vertex: Z) (visited_set1: (Z -> Prop)) (values1: (@list Z)) (neighbor: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (neighbor) ((Znth vertex rows inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (neighbor) ((Znth vertex rows inhabitant)) (0)) >= INT_MIN)) (PreH3 : ((Znth neighbor values1 0) <> 0)) (PreH4 : (((@Znth Z) (neighbor) ((Znth vertex rows inhabitant)) (0)) <> 0)) (PreH5 : (DFSAdjacencyMatrix.adjacency_matrix_model g rows )) (PreH6 : (neighbor < vertex_count_2)) (PreH7 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH8 : (0 < vertex_count_2)) (PreH9 : ((vertex_count_2 * vertex_count_2 ) < INT_MAX)) (PreH10 : (0 <= vertex)) (PreH11 : (vertex < vertex_count_2)) (PreH12 : (ZSimpleGraph.vertex_valid g vertex )) (PreH13 : (0 <= neighbor)) (PreH14 : (neighbor <= vertex_count_2)) (PreH15 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1 )) (PreH16 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1 )) (PreH17 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X )) (PreH18 : (ZSimpleGraph.visited_values g values1 visited_set1 )),
  (((matrix + (((vertex * vertex_count_2 ) + neighbor ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (neighbor) ((Znth vertex rows inhabitant)) (0)))
  **  (IntArray.missing_i (matrix + ((vertex * vertex_count_2 ) * sizeof(INT))) neighbor 0 vertex_count_2 (Znth vertex rows inhabitant) )
  **  (IntArray2.missing_i matrix vertex 0 vertex_count_2 vertex_count_2 rows )
|--
  EX (visited_set2: (Z -> Prop)) ,
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ ((vertex_count_2 * vertex_count_2 ) < INT_MAX) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (0 <= neighbor) ”
  &&  “ (neighbor < vertex_count_2) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (DFSAdjacencyMatrix.processed_neighbors g vertex (neighbor + 1 ) visited_set2 ) ”
  &&  “ (DFSAdjacencyMatrix.visited_extension visited_set visited_set2 ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set2)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X ) ”
  &&  “ (ZSimpleGraph.visited_values g values1 visited_set2 ) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
).

Definition dfs_adjacency_matrix_entail_wit_5 :=
(
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (visited_set2: (Z -> Prop)) (values2: (@list Z)) (neighbor: Z)  (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : (0 < vertex_count_2)) (PreH3 : ((vertex_count_2 * vertex_count_2 ) < INT_MAX)) (PreH4 : (0 <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : (0 <= neighbor)) (PreH7 : (neighbor < vertex_count_2)) (PreH8 : (ZSimpleGraph.vertex_valid g vertex )) (PreH9 : (DFSAdjacencyMatrix.processed_neighbors g vertex (neighbor + 1 ) visited_set2 )) (PreH10 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set2 )) (PreH11 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set2)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X )) (PreH12 : (ZSimpleGraph.visited_values g values2 visited_set2 )),
  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
  **  (IntArray.full visited_2 vertex_count_2 values2 )
|--
  EX (visited_set1: (Z -> Prop))  (values1: (@list Z)) ,
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ ((vertex_count_2 * vertex_count_2 ) < INT_MAX) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (0 <= (neighbor + 1 )) ”
  &&  “ ((neighbor + 1 ) <= vertex_count_2) ”
  &&  “ (DFSAdjacencyMatrix.processed_neighbors g vertex (neighbor + 1 ) visited_set1 ) ”
  &&  “ (DFSAdjacencyMatrix.visited_extension visited_set visited_set1 ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X ) ”
  &&  “ (ZSimpleGraph.visited_values g values1 visited_set1 ) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
  **  (IntArray.full visited_2 vertex_count_2 values1 )
) \/
(
forall (g: G) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (vertex_count_2: Z) (vertex: Z) (visited_set2: (Z -> Prop)) (values2: (@list Z)) (neighbor: Z)  (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : (0 < vertex_count_2)) (PreH3 : ((vertex_count_2 * vertex_count_2 ) < INT_MAX)) (PreH4 : (0 <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : (0 <= neighbor)) (PreH7 : (neighbor < vertex_count_2)) (PreH8 : (ZSimpleGraph.vertex_valid g vertex )) (PreH9 : (DFSAdjacencyMatrix.processed_neighbors g vertex (neighbor + 1 ) visited_set2 )) (PreH10 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set2 )) (PreH11 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set2)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X )) (PreH12 : (ZSimpleGraph.visited_values g values2 visited_set2 )),
  TT && emp 
|--
  EX (visited_set1: (Z -> Prop)) ,
  “ (0 <= (neighbor + 1 )) ”
  &&  “ ((neighbor + 1 ) <= (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (DFSAdjacencyMatrix.processed_neighbors g vertex (neighbor + 1 ) visited_set1 ) ”
  &&  “ (DFSAdjacencyMatrix.visited_extension visited_set visited_set1 ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X ) ”
  &&  “ (ZSimpleGraph.visited_values g values2 visited_set1 ) ”
  &&  emp
).

Definition dfs_adjacency_matrix_return_wit_1 :=
(
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (visited_set1: (Z -> Prop)) (values1: (@list Z)) (neighbor: Z)  (PreH1 : (neighbor >= vertex_count_2)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : (0 < vertex_count_2)) (PreH4 : ((vertex_count_2 * vertex_count_2 ) < INT_MAX)) (PreH5 : (0 <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex )) (PreH8 : (0 <= neighbor)) (PreH9 : (neighbor <= vertex_count_2)) (PreH10 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1 )) (PreH11 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1 )) (PreH12 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X )) (PreH13 : (ZSimpleGraph.visited_values g values1 visited_set1 )),
  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
  **  (IntArray.full visited_2 vertex_count_2 values1 )
|--
  EX (low_visited_set: (Z -> Prop)) ,
  “ (DFSAdjacencyMatrix.visited_extension visited_set low_visited_set ) ”
  &&  “ (low_visited_set vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (low_visited_set)) ((@Monad.ret ( StateRelMonad.M  (Z -> Prop)) _ unit) (tt)) X ) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
  **  (DFSAdjacencyMatrix.visited visited_2 g low_visited_set )
) \/
(
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (visited_set1: (Z -> Prop)) (values1: (@list Z)) (neighbor: Z)  (PreH1 : (neighbor >= vertex_count_2)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : (0 < vertex_count_2)) (PreH4 : ((vertex_count_2 * vertex_count_2 ) < INT_MAX)) (PreH5 : (0 <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex )) (PreH8 : (0 <= neighbor)) (PreH9 : (neighbor <= vertex_count_2)) (PreH10 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1 )) (PreH11 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1 )) (PreH12 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X )) (PreH13 : (ZSimpleGraph.visited_values g values1 visited_set1 )),
  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
  **  (IntArray.full visited_2 vertex_count_2 values1 )
|--
  EX (low_visited_set: (Z -> Prop)) ,
  “ (DFSAdjacencyMatrix.visited_extension visited_set low_visited_set ) ”
  &&  “ (low_visited_set vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (low_visited_set)) ((@Monad.ret ( StateRelMonad.M  (Z -> Prop)) _ unit) (tt)) X ) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
  **  (DFSAdjacencyMatrix.visited visited_2 g low_visited_set )
).

Definition dfs_adjacency_matrix_partial_solve_wit_1 :=
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (values: (@list Z))  (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : (0 < vertex_count_2)) (PreH3 : ((vertex_count_2 * vertex_count_2 ) < INT_MAX)) (PreH4 : (0 <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : (ZSimpleGraph.vertex_valid g vertex )) (PreH7 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set)) (DFSAdjacencyMatrix.dfs_program (g) (vertex)) X )) (PreH8 : (ZSimpleGraph.visited_values g values visited_set )),
  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
  **  (IntArray.full visited_2 vertex_count_2 values )
|--
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ ((vertex_count_2 * vertex_count_2 ) < INT_MAX) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set)) (DFSAdjacencyMatrix.dfs_program (g) (vertex)) X ) ”
  &&  “ (ZSimpleGraph.visited_values g values visited_set ) ”
  &&  (((visited_2 + (vertex * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i visited_2 vertex 0 vertex_count_2 values )
  **  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
.

Definition dfs_adjacency_matrix_partial_solve_wit_2 :=
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (visited_set1: (Z -> Prop)) (values1: (@list Z)) (neighbor: Z)  `(Inhabited (@list Z)) (PreH1 : (neighbor < vertex_count_2)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : (0 < vertex_count_2)) (PreH4 : ((vertex_count_2 * vertex_count_2 ) < INT_MAX)) (PreH5 : (0 <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex )) (PreH8 : (0 <= neighbor)) (PreH9 : (neighbor <= vertex_count_2)) (PreH10 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1 )) (PreH11 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1 )) (PreH12 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X )) (PreH13 : (ZSimpleGraph.visited_values g values1 visited_set1 )),
  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
  **  (IntArray.full visited_2 vertex_count_2 values1 )
|--
  “ (DFSAdjacencyMatrix.adjacency_matrix_model g rows ) ”
  &&  “ (neighbor < vertex_count_2) ”
  &&  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ ((vertex_count_2 * vertex_count_2 ) < INT_MAX) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (0 <= neighbor) ”
  &&  “ (neighbor <= vertex_count_2) ”
  &&  “ (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1 ) ”
  &&  “ (DFSAdjacencyMatrix.visited_extension visited_set visited_set1 ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X ) ”
  &&  “ (ZSimpleGraph.visited_values g values1 visited_set1 ) ”
  &&  (((matrix + (((vertex * vertex_count_2 ) + neighbor ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (neighbor) ((Znth vertex rows inhabitant)) (0)))
  **  (IntArray.missing_i (matrix + ((vertex * vertex_count_2 ) * sizeof(INT))) neighbor 0 vertex_count_2 (Znth vertex rows inhabitant) )
  **  (IntArray2.missing_i matrix vertex 0 vertex_count_2 vertex_count_2 rows )
  **  (IntArray.full visited_2 vertex_count_2 values1 )
.

Definition dfs_adjacency_matrix_partial_solve_wit_3 :=
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (visited_set1: (Z -> Prop)) (values1: (@list Z)) (neighbor: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (neighbor) ((Znth vertex rows inhabitant)) (0)) <> 0)) (PreH2 : (DFSAdjacencyMatrix.adjacency_matrix_model g rows )) (PreH3 : (neighbor < vertex_count_2)) (PreH4 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH5 : (0 < vertex_count_2)) (PreH6 : ((vertex_count_2 * vertex_count_2 ) < INT_MAX)) (PreH7 : (0 <= vertex)) (PreH8 : (vertex < vertex_count_2)) (PreH9 : (ZSimpleGraph.vertex_valid g vertex )) (PreH10 : (0 <= neighbor)) (PreH11 : (neighbor <= vertex_count_2)) (PreH12 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1 )) (PreH13 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1 )) (PreH14 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X )) (PreH15 : (ZSimpleGraph.visited_values g values1 visited_set1 )),
  (((matrix + (((vertex * vertex_count_2 ) + neighbor ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (neighbor) ((Znth vertex rows inhabitant)) (0)))
  **  (IntArray.missing_i (matrix + ((vertex * vertex_count_2 ) * sizeof(INT))) neighbor 0 vertex_count_2 (Znth vertex rows inhabitant) )
  **  (IntArray2.missing_i matrix vertex 0 vertex_count_2 vertex_count_2 rows )
  **  (IntArray.full visited_2 vertex_count_2 values1 )
|--
  “ (((@Znth Z) (neighbor) ((Znth vertex rows inhabitant)) (0)) <> 0) ”
  &&  “ (DFSAdjacencyMatrix.adjacency_matrix_model g rows ) ”
  &&  “ (neighbor < vertex_count_2) ”
  &&  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ ((vertex_count_2 * vertex_count_2 ) < INT_MAX) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (0 <= neighbor) ”
  &&  “ (neighbor <= vertex_count_2) ”
  &&  “ (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1 ) ”
  &&  “ (DFSAdjacencyMatrix.visited_extension visited_set visited_set1 ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X ) ”
  &&  “ (ZSimpleGraph.visited_values g values1 visited_set1 ) ”
  &&  (((visited_2 + (neighbor * sizeof(INT)))) # Int  |-> (Znth neighbor values1 0))
  **  (IntArray.missing_i visited_2 neighbor 0 vertex_count_2 values1 )
  **  (((matrix + (((vertex * vertex_count_2 ) + neighbor ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (neighbor) ((Znth vertex rows inhabitant)) (0)))
  **  (IntArray.missing_i (matrix + ((vertex * vertex_count_2 ) * sizeof(INT))) neighbor 0 vertex_count_2 (Znth vertex rows inhabitant) )
  **  (IntArray2.missing_i matrix vertex 0 vertex_count_2 vertex_count_2 rows )
.

Definition dfs_adjacency_matrix_partial_solve_wit_4 :=
forall (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (call_visited_set: (Z -> Prop)) (neighbor: Z)  (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : (0 < vertex_count_2)) (PreH3 : ((vertex_count_2 * vertex_count_2 ) < INT_MAX)) (PreH4 : (0 <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : (0 <= neighbor)) (PreH7 : (neighbor < vertex_count_2)) (PreH8 : (ZSimpleGraph.vertex_valid g vertex )) (PreH9 : (ZSimpleGraph.vertex_valid g neighbor )) (PreH10 : (ZSimpleGraph.graph_step g vertex neighbor )) (PreH11 : ~((call_visited_set neighbor ))) (PreH12 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor call_visited_set )) (PreH13 : (DFSAdjacencyMatrix.visited_extension visited_set call_visited_set )) (PreH14 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (call_visited_set)) ((@Monad.bind ( StateRelMonad.M  (Z -> Prop)) _ unit unit) ((DFSAdjacencyMatrix.dfs_program (g) (neighbor))) ((DFSAdjacencyMatrix.dfs_continue (g) (vertex)))) X )),
  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
  **  (DFSAdjacencyMatrix.visited visited_2 g call_visited_set )
|--
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ ((vertex_count_2 * vertex_count_2 ) < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g neighbor ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (call_visited_set)) ((@Monad.bind ( StateRelMonad.M  (Z -> Prop)) _ unit unit) ((DFSAdjacencyMatrix.dfs_program (g) (neighbor))) ((DFSAdjacencyMatrix.dfs_continue (g) (vertex)))) X ) ”
  &&  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ ((vertex_count_2 * vertex_count_2 ) < INT_MAX) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (0 <= neighbor) ”
  &&  “ (neighbor < vertex_count_2) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (ZSimpleGraph.vertex_valid g neighbor ) ”
  &&  “ (ZSimpleGraph.graph_step g vertex neighbor ) ”
  &&  “ ~((call_visited_set neighbor )) ”
  &&  “ (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor call_visited_set ) ”
  &&  “ (DFSAdjacencyMatrix.visited_extension visited_set call_visited_set ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (call_visited_set)) ((@Monad.bind ( StateRelMonad.M  (Z -> Prop)) _ unit unit) ((DFSAdjacencyMatrix.dfs_program (g) (neighbor))) ((DFSAdjacencyMatrix.dfs_continue (g) (vertex)))) X ) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
  **  (DFSAdjacencyMatrix.visited visited_2 g call_visited_set )
.

(* Shallow FunAssertion specs for dfs_adjacency_matrix. *)
Definition dfs_adjacency_matrix_sig : FuncSig := ([ * i32; i32;  * i32; i32], void)%ctype.

Definition dfs_adjacency_matrix_low_level_spec : naive_C_Rules.Spec dfs_adjacency_matrix_sig :=
  fun F =>
ALL (g: G),
ALL (rows: (@list (@list Z))),
ALL (visited_set: (Z -> Prop)),
ALL (X: (unit -> ((Z -> Prop) -> Prop))),
HoareFun ([ * i32; i32;  * i32; i32], void)%ctype
  (fun '((_ as matrix), ((_ as vertex_count_2), ((_ as visited_2), (_ as vertex)))) =>
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ ((vertex_count_2 * vertex_count_2 ) < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set)) (DFSAdjacencyMatrix.dfs_program (g) (vertex)) X ) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
  **  (DFSAdjacencyMatrix.visited visited_2 g visited_set )))
  (fun '((_ as matrix), ((_ as vertex_count_2), ((_ as visited_2), (_ as vertex)))) (_ : unit) =>
  (EX (low_visited_set: (Z -> Prop)) ,
  “ (DFSAdjacencyMatrix.visited_extension visited_set low_visited_set ) ”
  &&  “ (low_visited_set vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (low_visited_set)) ((@Monad.ret ( StateRelMonad.M  (Z -> Prop)) _ unit) (tt)) X ) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
  **  (DFSAdjacencyMatrix.visited visited_2 g low_visited_set )))
  F.

Definition dfs_adjacency_matrix_bind_spec : naive_C_Rules.Spec dfs_adjacency_matrix_sig :=
  fun F =>
ALL B : Type,
ALL (g: G),
ALL (rows: (@list (@list Z))),
ALL (visited_set: (Z -> Prop)),
ALL (c: (unit -> (@ StateRelMonad.M  (Z -> Prop) B))),
ALL (X: (B -> ((Z -> Prop) -> Prop))),
HoareFun ([ * i32; i32;  * i32; i32], void)%ctype
  (fun '((_ as matrix), ((_ as vertex_count_2), ((_ as visited_2), (_ as vertex)))) =>
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ ((vertex_count_2 * vertex_count_2 ) < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) B) ((@eq (Z -> Prop)) (visited_set)) ((@Monad.bind ( StateRelMonad.M  (Z -> Prop)) _ unit B) ((DFSAdjacencyMatrix.dfs_program (g) (vertex))) (c)) X ) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
  **  (DFSAdjacencyMatrix.visited visited_2 g visited_set )))
  (fun '((_ as matrix), ((_ as vertex_count_2), ((_ as visited_2), (_ as vertex)))) (_ : unit) =>
  (EX (bind_visited_set: (Z -> Prop)) ,
  “ (DFSAdjacencyMatrix.visited_extension visited_set bind_visited_set ) ”
  &&  “ (bind_visited_set vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) B) ((@eq (Z -> Prop)) (bind_visited_set)) ((@applyf unit (@ StateRelMonad.M  (Z -> Prop) B)) (c) (tt)) X ) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
  **  (DFSAdjacencyMatrix.visited visited_2 g bind_visited_set )))
  F.

Definition dfs_adjacency_matrix_high_level_spec : naive_C_Rules.Spec dfs_adjacency_matrix_sig :=
  fun F =>
ALL (g: G),
ALL (initial_visited_set: (Z -> Prop)),
HoareFun ([ * i32; i32;  * i32; i32], void)%ctype
  (fun '((_ as matrix), ((_ as vertex_count_2), ((_ as visited_2), (_ as vertex)))) =>
  (EX (rows: (@list (@list Z))) ,
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ ((vertex_count_2 * vertex_count_2 ) < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (DFSAdjacencyMatrix.empty_visited initial_visited_set ) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
  **  (DFSAdjacencyMatrix.visited visited_2 g initial_visited_set )))
  (fun '((_ as matrix), ((_ as vertex_count_2), ((_ as visited_2), (_ as vertex)))) (_ : unit) =>
  (EX (high_visited_set: (Z -> Prop))  (rows_2: (@list (@list Z))) ,
  “ forall (v : Z), ((high_visited_set v ) -> (DFSAdjacencyMatrix.graph_reachable g vertex v )) ”
  &&  “ forall (v : Z), ((DFSAdjacencyMatrix.graph_reachable g vertex v ) -> (high_visited_set v )) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows_2 )
  **  (DFSAdjacencyMatrix.visited visited_2 g high_visited_set )))
  F.

Definition dfs_adjacency_matrix_low_level_spec_entail_bind_spec :=
forall (B: Type) (g: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (c: (unit -> (@ StateRelMonad.M  (Z -> Prop) B))) (X: (B -> ((Z -> Prop) -> Prop))) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) ,
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ ((vertex_count_2 * vertex_count_2 ) < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) B) ((@eq (Z -> Prop)) (visited_set)) ((@Monad.bind ( StateRelMonad.M  (Z -> Prop)) _ unit B) ((DFSAdjacencyMatrix.dfs_program (g) (vertex))) (c)) X ) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
  **  (DFSAdjacencyMatrix.visited visited_2 g visited_set ))
|--
EX (g_2: G) (rows_2: (@list (@list Z))) (visited_set_2: (Z -> Prop)) (X_2: (unit -> ((Z -> Prop) -> Prop))) ,
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g_2))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ ((vertex_count_2 * vertex_count_2 ) < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g_2 vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set_2)) (DFSAdjacencyMatrix.dfs_program (g_2) (vertex)) X_2 ) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g_2)) matrix rows_2 )
  **  (DFSAdjacencyMatrix.visited visited_2 g_2 visited_set_2 ))
  **
  (  (EX (low_visited_set: (Z -> Prop)) ,
  “ (DFSAdjacencyMatrix.visited_extension visited_set_2 low_visited_set ) ”
  &&  “ (low_visited_set vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (low_visited_set)) ((@Monad.ret ( StateRelMonad.M  (Z -> Prop)) _ unit) (tt)) X_2 ) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g_2)) matrix rows_2 )
  **  (DFSAdjacencyMatrix.visited visited_2 g_2 low_visited_set ))
  -*
  (EX (bind_visited_set: (Z -> Prop)) ,
  “ (DFSAdjacencyMatrix.visited_extension visited_set bind_visited_set ) ”
  &&  “ (bind_visited_set vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) B) ((@eq (Z -> Prop)) (bind_visited_set)) ((@applyf unit (@ StateRelMonad.M  (Z -> Prop) B)) (c) (tt)) X ) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows )
  **  (DFSAdjacencyMatrix.visited visited_2 g bind_visited_set )))
.

Definition dfs_adjacency_matrix_low_level_spec_entail_high_level_spec :=
forall (g: G) (initial_visited_set: (Z -> Prop)) (matrix: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) ,
  (EX (rows_2: (@list (@list Z))) ,
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ ((vertex_count_2 * vertex_count_2 ) < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (DFSAdjacencyMatrix.empty_visited initial_visited_set ) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows_2 )
  **  (DFSAdjacencyMatrix.visited visited_2 g initial_visited_set ))
|--
EX (g_2: G) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) ,
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g_2))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ ((vertex_count_2 * vertex_count_2 ) < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g_2 vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set)) (DFSAdjacencyMatrix.dfs_program (g_2) (vertex)) X ) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g_2)) matrix rows )
  **  (DFSAdjacencyMatrix.visited visited_2 g_2 visited_set ))
  **
  (  (EX (low_visited_set: (Z -> Prop)) ,
  “ (DFSAdjacencyMatrix.visited_extension visited_set low_visited_set ) ”
  &&  “ (low_visited_set vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (low_visited_set)) ((@Monad.ret ( StateRelMonad.M  (Z -> Prop)) _ unit) (tt)) X ) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g_2)) matrix rows )
  **  (DFSAdjacencyMatrix.visited visited_2 g_2 low_visited_set ))
  -*
  (EX (high_visited_set: (Z -> Prop))  (rows_3: (@list (@list Z))) ,
  “ forall (v : Z), ((high_visited_set v ) -> (DFSAdjacencyMatrix.graph_reachable g vertex v )) ”
  &&  “ forall (v : Z), ((DFSAdjacencyMatrix.graph_reachable g vertex v ) -> (high_visited_set v )) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows_3 )
  **  (DFSAdjacencyMatrix.visited visited_2 g high_visited_set )))
.

Module Type VC_Correct.

Include safeexec_Strategy_Correct.
Include array2_Strategy_Correct.
Include int_ptr_array2_Strategy_Correct.
Include graph_matrix_Strategy_Correct.

Axiom proof_of_dfs_adjacency_matrix_safety_wit_1 : dfs_adjacency_matrix_safety_wit_1.
Axiom proof_of_dfs_adjacency_matrix_safety_wit_2 : dfs_adjacency_matrix_safety_wit_2.
Axiom proof_of_dfs_adjacency_matrix_safety_wit_3 : dfs_adjacency_matrix_safety_wit_3.
Axiom proof_of_dfs_adjacency_matrix_safety_wit_4 : dfs_adjacency_matrix_safety_wit_4.
Axiom proof_of_dfs_adjacency_matrix_safety_wit_5 : dfs_adjacency_matrix_safety_wit_5.
Axiom proof_of_dfs_adjacency_matrix_safety_wit_6 : dfs_adjacency_matrix_safety_wit_6.
Axiom proof_of_dfs_adjacency_matrix_safety_wit_7 : dfs_adjacency_matrix_safety_wit_7.
Axiom proof_of_dfs_adjacency_matrix_safety_wit_8 : dfs_adjacency_matrix_safety_wit_8.
Axiom proof_of_dfs_adjacency_matrix_entail_wit_1 : dfs_adjacency_matrix_entail_wit_1.
Axiom proof_of_dfs_adjacency_matrix_entail_wit_2 : dfs_adjacency_matrix_entail_wit_2.
Axiom proof_of_dfs_adjacency_matrix_entail_wit_3 : dfs_adjacency_matrix_entail_wit_3.
Axiom proof_of_dfs_adjacency_matrix_entail_wit_4_1 : dfs_adjacency_matrix_entail_wit_4_1.
Axiom proof_of_dfs_adjacency_matrix_entail_wit_4_2 : dfs_adjacency_matrix_entail_wit_4_2.
Axiom proof_of_dfs_adjacency_matrix_entail_wit_4_3 : dfs_adjacency_matrix_entail_wit_4_3.
Axiom proof_of_dfs_adjacency_matrix_entail_wit_5 : dfs_adjacency_matrix_entail_wit_5.
Axiom proof_of_dfs_adjacency_matrix_return_wit_1 : dfs_adjacency_matrix_return_wit_1.
Axiom proof_of_dfs_adjacency_matrix_partial_solve_wit_1 : dfs_adjacency_matrix_partial_solve_wit_1.
Axiom proof_of_dfs_adjacency_matrix_partial_solve_wit_2 : dfs_adjacency_matrix_partial_solve_wit_2.
Axiom proof_of_dfs_adjacency_matrix_partial_solve_wit_3 : dfs_adjacency_matrix_partial_solve_wit_3.
Axiom proof_of_dfs_adjacency_matrix_partial_solve_wit_4 : dfs_adjacency_matrix_partial_solve_wit_4.
Axiom proof_of_dfs_adjacency_matrix_low_level_spec_entail_bind_spec : dfs_adjacency_matrix_low_level_spec_entail_bind_spec.
Axiom proof_of_dfs_adjacency_matrix_low_level_spec_entail_high_level_spec : dfs_adjacency_matrix_low_level_spec_entail_high_level_spec.

End VC_Correct.
