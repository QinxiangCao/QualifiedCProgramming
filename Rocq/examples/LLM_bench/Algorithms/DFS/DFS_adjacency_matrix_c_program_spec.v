From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.DFS Require Export DFS_adjacency_matrix_c_program.
Import naive_C_Rules.
From SimpleC.Verification Require Import SafeExecPrelude.
Require Import SimpleC.EE.QCP_demos_LLM.graph_matrix_lib.
Require Import Algorithms.DFS.DFS.
Require Import SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_lib.
Import ZSimpleGraph.
Module Export ProgramPredicates := DFS_adjacency_matrix_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module dfs_adjacency_matrix.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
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
End WithCEnv.
End dfs_adjacency_matrix.
End Specs.

Module FnPtrSpec.
Module dfs_adjacency_matrix.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "dfs_adjacency_matrix" ) ) Specs.dfs_adjacency_matrix.low_level_spec.
Definition bind_spec : Assertion :=
  func_ptr_spec ( &( "dfs_adjacency_matrix" ) ) Specs.dfs_adjacency_matrix.bind_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "dfs_adjacency_matrix" ) ) Specs.dfs_adjacency_matrix.high_level_spec.
End WithCEnv.
End dfs_adjacency_matrix.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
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

End NamedFunctionSpecs.
