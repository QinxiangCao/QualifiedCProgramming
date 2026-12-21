import SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



open MonadLib.StateRelMonad
open DFSAdjacencyMatrix2Darray

private noncomputable def canonical_dfs_adjacency_matrix_2Darray_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex)) (PreH5 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyMatrix2Darray.dfs_program (g) (vertex)) X)) ,
  (DFSAdjacencyMatrix2Darray.store_graph matrix g rows)
  ** (DFSAdjacencyMatrix2Darray.visited visited_2 g visited_set)
|--
  EX values : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyMatrix2Darray.dfs_program (g) (vertex)) X) ” &&
  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2) ” &&
  “ (ZSimpleGraph.visited_values g values visited_set) ”
  &&  (naive_C_Rules.IntPtrArray2.full matrix vertex_count_2 rows)
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 values)
) ∨
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex)) (PreH5 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyMatrix2Darray.dfs_program (g) (vertex)) X)) ,
  (DFSAdjacencyMatrix2Darray.store_graph matrix g rows)
  ** (DFSAdjacencyMatrix2Darray.visited visited_2 g visited_set)
|--
  EX values : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyMatrix2Darray.dfs_program (g) (vertex)) X) ” &&
  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2) ” &&
  “ (ZSimpleGraph.visited_values g values visited_set) ”
  &&  (naive_C_Rules.IntPtrArray2.full matrix vertex_count_2 rows)
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 values)
)

theorem proof_of_dfs_adjacency_matrix_2Darray_entail_wit_1 : SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_goal.dfs_adjacency_matrix_2Darray_entail_wit_1 := by
  change canonical_dfs_adjacency_matrix_2Darray_entail_wit_1
  unfold canonical_dfs_adjacency_matrix_2Darray_entail_wit_1
  right
  intro g rows visited_set X matrix vertex_count_2 visited_2 vertex H1 H2 H3 H4 H5
  unfold store_graph visited
  Intros values
  pureIntros
  have hm:adjacency_matrix_model g rows := by assumption
  have hrow:=row_length g rows vertex hm H4
  have hv:0≤vertex ∧ vertex<vertex_count_2 := by rw[H1];exact H4
  rw[H1]
  Exists values
  entailer!

private noncomputable def canonical_dfs_adjacency_matrix_2Darray_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (values : (List Int)) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : ((0 : Int) <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : (ZSimpleGraph.vertex_valid g vertex)) (PreH7 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyMatrix2Darray.dfs_program (g) (vertex)) X)) (PreH8 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows)) (PreH9 : (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2)) (PreH10 : (ZSimpleGraph.visited_values g values visited_set)) ,
  (naive_C_Rules.IntArray.full visited_2 vertex_count_2 ((@replace_Znth Int) (vertex) (1) (values)))
  ** (naive_C_Rules.IntPtrArray2.full matrix vertex_count_2 rows)
|--
  EX visited_set1 : (Int -> Prop), EX values1 : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= vertex_count_2) ” &&
  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex (0 : Int) visited_set1) ” &&
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set1) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X) ” &&
  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2) ” &&
  “ (ZSimpleGraph.visited_values g values1 visited_set1) ”
  &&  (naive_C_Rules.IntPtrArray2.full matrix vertex_count_2 rows)
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 values1)
) ∨
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (vertex_count_2 : Int) (vertex : Int) (values : (List Int)) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : ((0 : Int) <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : (ZSimpleGraph.vertex_valid g vertex)) (PreH7 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyMatrix2Darray.dfs_program (g) (vertex)) X)) (PreH8 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows)) (PreH9 : (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2)) (PreH10 : (ZSimpleGraph.visited_values g values visited_set)) ,
  TT && emp 
|--
  EX visited_set1 : (Int -> Prop),
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (ZSimpleGraph.vertex_count (g))) ” &&
  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex (0 : Int) visited_set1) ” &&
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set1) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g ((@replace_Znth Int) (vertex) (1) (values)) visited_set1) ”
  &&  emp
)

theorem proof_of_dfs_adjacency_matrix_2Darray_entail_wit_2 : SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_goal.dfs_adjacency_matrix_2Darray_entail_wit_2 := by
  change canonical_dfs_adjacency_matrix_2Darray_entail_wit_2
  unfold canonical_dfs_adjacency_matrix_2Darray_entail_wit_2
  right
  intro g rows visited_set X vertex_count_2 vertex values H1 H2 H3 H4 H5 H6 H7 H8 H9 H10
  let entered:=fun v=>visited_set v ∨ v=vertex
  have hv:=ZSimpleGraph.visited_after g values visited_set vertex H10 H6
  have hs:=safe_enter g vertex visited_set X H7
  have hp:processed_neighbors g vertex 0 entered := ⟨Or.inr rfl,by intro v h;omega⟩
  have he:visited_extension visited_set entered := fun _ h=>Or.inl h
  Exists entered
  entailer!

private noncomputable def canonical_dfs_adjacency_matrix_2Darray_entail_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (visited_set1 : (Int -> Prop)) (values1 : (List Int)) (neighbor : Int) ,
forall (PreH1 : (neighbor < vertex_count_2)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : ((0 : Int) < vertex_count_2)) (PreH4 : (vertex_count_2 < INT_MAX)) (PreH5 : ((0 : Int) <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex)) (PreH8 : ((0 : Int) <= neighbor)) (PreH9 : (neighbor <= vertex_count_2)) (PreH10 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor visited_set1)) (PreH11 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set1)) (PreH12 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X)) (PreH13 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows)) (PreH14 : (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2)) (PreH15 : (ZSimpleGraph.visited_values g values1 visited_set1)) ,
  (naive_C_Rules.IntPtrArray2.full matrix vertex_count_2 rows)
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 values1)
|--
  EX scan_visited_set : (Int -> Prop), EX scan_values : (List Int), EX row_ptr : Int,
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor scan_visited_set) ” &&
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set scan_visited_set) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (scan_visited_set)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X) ” &&
  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows) ” &&
  “ (ZSimpleGraph.visited_values g scan_values scan_visited_set) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2) ”
  &&  (naive_C_Rules.IntPtrArray2.missing_i matrix vertex_count_2 vertex row_ptr rows)
  ** (((matrix + (vertex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.IntArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 scan_values)
) ∨
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (vertex : Int) (visited_set1 : (Int -> Prop)) (values1 : (List Int)) (neighbor : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (neighbor < vertex_count_2)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : ((0 : Int) < vertex_count_2)) (PreH4 : (vertex_count_2 < INT_MAX)) (PreH5 : ((0 : Int) <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex)) (PreH8 : ((0 : Int) <= neighbor)) (PreH9 : (neighbor <= vertex_count_2)) (PreH10 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor visited_set1)) (PreH11 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set1)) (PreH12 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X)) (PreH13 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows)) (PreH14 : (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2)) (PreH15 : (ZSimpleGraph.visited_values g values1 visited_set1)) ,
  (naive_C_Rules.IntArray.full row_ptr ((@Zlength Int) ((Znth vertex rows __default))) (Znth vertex rows __default))
  ** (naive_C_Rules.IntPtrArray2.missing_i matrix vertex_count_2 vertex row_ptr rows)
|--
  EX scan_visited_set : (Int -> Prop),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor scan_visited_set) ” &&
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set scan_visited_set) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (scan_visited_set)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X) ” &&
  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows) ” &&
  “ (ZSimpleGraph.visited_values g values1 scan_visited_set) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2) ”
  &&  (naive_C_Rules.IntPtrArray2.missing_i matrix vertex_count_2 vertex row_ptr rows)
  ** (naive_C_Rules.IntArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))
)

theorem proof_of_dfs_adjacency_matrix_2Darray_entail_wit_3 : SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_goal.dfs_adjacency_matrix_2Darray_entail_wit_3 := by
  change canonical_dfs_adjacency_matrix_2Darray_entail_wit_3
  unfold canonical_dfs_adjacency_matrix_2Darray_entail_wit_3
  right
  intro g rows visited_set X matrix vertex_count_2 vertex visited_set1 values1 neighbor row_ptr_2 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
  have hv:0≤vertex ∧ vertex<Zlength rows := by rw[H13.2.1];exact H7
  rw[Znth_indep rows vertex __default [] hv]
  Exists visited_set1
  entailer!

private noncomputable def canonical_dfs_adjacency_matrix_2Darray_entail_wit_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (scan_visited_set : (Int -> Prop)) (scan_values : (List Int)) (row_ptr : Int) (neighbor : Int) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : ((0 : Int) <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : ((0 : Int) <= neighbor)) (PreH7 : (neighbor < vertex_count_2)) (PreH8 : (ZSimpleGraph.vertex_valid g vertex)) (PreH9 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor scan_visited_set)) (PreH10 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set scan_visited_set)) (PreH11 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (scan_visited_set)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X)) (PreH12 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows)) (PreH13 : (ZSimpleGraph.visited_values g scan_values scan_visited_set)) (PreH14 : (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2)) ,
  (naive_C_Rules.IntArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))
  ** (naive_C_Rules.IntPtrArray2.missing_i matrix vertex_count_2 vertex row_ptr rows)
  ** (((matrix + (vertex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 scan_values)
|--
  EX scan_visited_set2 : (Int -> Prop), EX scan_values2 : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ ((Znth neighbor ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))) (0 : Int)) = ((@Znth Int) (neighbor) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ((0 : Int)))) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor scan_visited_set2) ” &&
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set scan_visited_set2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (scan_visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X) ” &&
  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows) ” &&
  “ (ZSimpleGraph.visited_values g scan_values2 scan_visited_set2) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2) ”
  &&  (naive_C_Rules.IntPtrArray2.full matrix vertex_count_2 rows)
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 scan_values2)
) ∨
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (vertex : Int) (scan_visited_set : (Int -> Prop)) (scan_values : (List Int)) (row_ptr : Int) (neighbor : Int) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : ((0 : Int) <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : ((0 : Int) <= neighbor)) (PreH7 : (neighbor < vertex_count_2)) (PreH8 : (ZSimpleGraph.vertex_valid g vertex)) (PreH9 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor scan_visited_set)) (PreH10 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set scan_visited_set)) (PreH11 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (scan_visited_set)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X)) (PreH12 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows)) (PreH13 : (ZSimpleGraph.visited_values g scan_values scan_visited_set)) (PreH14 : (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2)) ,
  (naive_C_Rules.IntArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))
  ** (naive_C_Rules.IntPtrArray2.missing_i matrix vertex_count_2 vertex row_ptr rows)
  ** (((matrix + (vertex * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  EX scan_visited_set2 : (Int -> Prop),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ ((Znth neighbor ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))) (0 : Int)) = ((@Znth Int) (neighbor) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ((0 : Int)))) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor scan_visited_set2) ” &&
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set scan_visited_set2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (scan_visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X) ” &&
  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows) ” &&
  “ (ZSimpleGraph.visited_values g scan_values scan_visited_set2) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2) ”
  &&  (naive_C_Rules.IntPtrArray2.full matrix vertex_count_2 rows)
)

theorem proof_of_dfs_adjacency_matrix_2Darray_entail_wit_4 : SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_goal.dfs_adjacency_matrix_2Darray_entail_wit_4 := by
  change canonical_dfs_adjacency_matrix_2Darray_entail_wit_4
  unfold canonical_dfs_adjacency_matrix_2Darray_entail_wit_4
  right
  intro g rows visited_set X matrix vertex_count_2 vertex scan_visited_set scan_values row_ptr neighbor H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  have hf:=naive_C_Rules.IntPtrArray2.missing_i_merge_to_full matrix vertex vertex_count_2 row_ptr rows (Znth vertex rows []) ⟨H4,H5⟩
  rw[replace_Znth_Znth vertex rows []] at hf
  sep_apply hf
  Exists scan_visited_set
  entailer!

private noncomputable def canonical_dfs_adjacency_matrix_2Darray_entail_wit_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (scan_visited_set2 : (Int -> Prop)) (scan_values2 : (List Int)) (neighbor : Int) (edge_exists : Int) ,
forall (PreH1 : ((Znth neighbor scan_values2 (0 : Int)) = (0 : Int))) (PreH2 : (edge_exists ≠ (0 : Int))) (PreH3 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH4 : ((0 : Int) < vertex_count_2)) (PreH5 : (vertex_count_2 < INT_MAX)) (PreH6 : ((0 : Int) <= vertex)) (PreH7 : (vertex < vertex_count_2)) (PreH8 : ((0 : Int) <= neighbor)) (PreH9 : (neighbor < vertex_count_2)) (PreH10 : (edge_exists = ((@Znth Int) (neighbor) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ((0 : Int))))) (PreH11 : (ZSimpleGraph.vertex_valid g vertex)) (PreH12 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor scan_visited_set2)) (PreH13 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set scan_visited_set2)) (PreH14 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (scan_visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X)) (PreH15 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows)) (PreH16 : (ZSimpleGraph.visited_values g scan_values2 scan_visited_set2)) (PreH17 : (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2)) ,
  (naive_C_Rules.IntArray.full visited_2 vertex_count_2 scan_values2)
  ** (naive_C_Rules.IntPtrArray2.full matrix vertex_count_2 rows)
|--
  EX call_visited_set : (Int -> Prop),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (edge_exists = ((@Znth Int) (neighbor) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ((0 : Int)))) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (ZSimpleGraph.vertex_valid g neighbor) ” &&
  “ (ZSimpleGraph.graph_step g vertex neighbor) ” &&
  “ ¬((call_visited_set neighbor)) ” &&
  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2) ” &&
  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor call_visited_set) ” &&
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set call_visited_set) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (call_visited_set)) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit Unit) ((DFSAdjacencyMatrix2Darray.dfs_program (g) (neighbor))) ((DFSAdjacencyMatrix2Darray.dfs_continue (g) (vertex)))) X) ”
  &&  (DFSAdjacencyMatrix2Darray.store_graph matrix g rows)
  ** (DFSAdjacencyMatrix2Darray.visited visited_2 g call_visited_set)
) ∨
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (scan_visited_set2 : (Int -> Prop)) (scan_values2 : (List Int)) (neighbor : Int) (edge_exists : Int) ,
forall (PreH1 : ((Znth neighbor scan_values2 (0 : Int)) = (0 : Int))) (PreH2 : (edge_exists ≠ (0 : Int))) (PreH3 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH4 : ((0 : Int) < vertex_count_2)) (PreH5 : (vertex_count_2 < INT_MAX)) (PreH6 : ((0 : Int) <= vertex)) (PreH7 : (vertex < vertex_count_2)) (PreH8 : ((0 : Int) <= neighbor)) (PreH9 : (neighbor < vertex_count_2)) (PreH10 : (edge_exists = ((@Znth Int) (neighbor) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ((0 : Int))))) (PreH11 : (ZSimpleGraph.vertex_valid g vertex)) (PreH12 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor scan_visited_set2)) (PreH13 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set scan_visited_set2)) (PreH14 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (scan_visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X)) (PreH15 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows)) (PreH16 : (ZSimpleGraph.visited_values g scan_values2 scan_visited_set2)) (PreH17 : (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2)) ,
  (naive_C_Rules.IntArray.full visited_2 vertex_count_2 scan_values2)
  ** (naive_C_Rules.IntPtrArray2.full matrix vertex_count_2 rows)
|--
  EX call_visited_set : (Int -> Prop),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (edge_exists = ((@Znth Int) (neighbor) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ((0 : Int)))) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (ZSimpleGraph.vertex_valid g neighbor) ” &&
  “ (ZSimpleGraph.graph_step g vertex neighbor) ” &&
  “ ¬((call_visited_set neighbor)) ” &&
  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2) ” &&
  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor call_visited_set) ” &&
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set call_visited_set) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (call_visited_set)) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit Unit) ((DFSAdjacencyMatrix2Darray.dfs_program (g) (neighbor))) ((DFSAdjacencyMatrix2Darray.dfs_continue (g) (vertex)))) X) ”
  &&  (DFSAdjacencyMatrix2Darray.store_graph matrix g rows)
  ** (DFSAdjacencyMatrix2Darray.visited visited_2 g call_visited_set)
)

theorem proof_of_dfs_adjacency_matrix_2Darray_entail_wit_5 : SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_goal.dfs_adjacency_matrix_2Darray_entail_wit_5 := by
  change canonical_dfs_adjacency_matrix_2Darray_entail_wit_5
  unfold canonical_dfs_adjacency_matrix_2Darray_entail_wit_5
  right
  intro g rows visited_set X matrix vertex_count_2 visited_2 vertex scan_visited_set2 scan_values2 neighbor edge_exists H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  have hv:ZSimpleGraph.vertex_valid g neighbor := by change 0≤neighbor ∧ neighbor<ZSimpleGraph.vertex_count g;omega
  have he:ZSimpleGraph.graph_step g vertex neighbor := (matrix_edge g rows vertex neighbor H15 H11 hv).mp (by rw[←H10];exact H2)
  have hn:¬scan_visited_set2 neighbor := by intro h;exact (visited_bit g scan_values2 scan_visited_set2 neighbor H16 hv).mpr h H1
  have hs:=safe_call g vertex neighbor scan_visited_set2 X H14 he hn
  Exists scan_visited_set2
  unfold store_graph visited
  Exists scan_values2
  rw[←H3]
  entailer!

private noncomputable def canonical_dfs_adjacency_matrix_2Darray_entail_wit_6_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (call_visited_set : (Int -> Prop)) (neighbor : Int) (edge_exists : Int) (bind_visited_set : (Int -> Prop)) ,
forall (PreH1 : (DFSAdjacencyMatrix2Darray.visited_extension call_visited_set bind_visited_set)) (PreH2 : (bind_visited_set neighbor)) (PreH3 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (bind_visited_set)) ((@applyf Unit ( MonadLib.StateRelMonad.M  (Int -> Prop) Unit)) ((DFSAdjacencyMatrix2Darray.dfs_continue (g) (vertex))) ( Unit.unit )) X)) (PreH4 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH5 : ((0 : Int) < vertex_count_2)) (PreH6 : (vertex_count_2 < INT_MAX)) (PreH7 : ((0 : Int) <= vertex)) (PreH8 : (vertex < vertex_count_2)) (PreH9 : ((0 : Int) <= neighbor)) (PreH10 : (neighbor < vertex_count_2)) (PreH11 : (edge_exists = ((@Znth Int) (neighbor) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ((0 : Int))))) (PreH12 : (ZSimpleGraph.vertex_valid g vertex)) (PreH13 : (ZSimpleGraph.vertex_valid g neighbor)) (PreH14 : (ZSimpleGraph.graph_step g vertex neighbor)) (PreH15 : ¬((call_visited_set neighbor))) (PreH16 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows)) (PreH17 : (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2)) (PreH18 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor call_visited_set)) (PreH19 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set call_visited_set)) ,
  (DFSAdjacencyMatrix2Darray.store_graph matrix g rows)
  ** (DFSAdjacencyMatrix2Darray.visited visited_2 g bind_visited_set)
|--
  EX visited_set2 : (Int -> Prop), EX values2 : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (edge_exists = ((@Znth Int) (neighbor) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ((0 : Int)))) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex (neighbor + 1) visited_set2) ” &&
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X) ” &&
  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2) ” &&
  “ (ZSimpleGraph.visited_values g values2 visited_set2) ”
  &&  (naive_C_Rules.IntPtrArray2.full matrix vertex_count_2 rows)
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 values2)
) ∨
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (call_visited_set : (Int -> Prop)) (neighbor : Int) (edge_exists : Int) (bind_visited_set : (Int -> Prop)) ,
forall (PreH1 : (DFSAdjacencyMatrix2Darray.visited_extension call_visited_set bind_visited_set)) (PreH2 : (bind_visited_set neighbor)) (PreH3 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (bind_visited_set)) ((@applyf Unit ( MonadLib.StateRelMonad.M  (Int -> Prop) Unit)) ((DFSAdjacencyMatrix2Darray.dfs_continue (g) (vertex))) ( Unit.unit )) X)) (PreH4 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH5 : ((0 : Int) < vertex_count_2)) (PreH6 : (vertex_count_2 < INT_MAX)) (PreH7 : ((0 : Int) <= vertex)) (PreH8 : (vertex < vertex_count_2)) (PreH9 : ((0 : Int) <= neighbor)) (PreH10 : (neighbor < vertex_count_2)) (PreH11 : (edge_exists = ((@Znth Int) (neighbor) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ((0 : Int))))) (PreH12 : (ZSimpleGraph.vertex_valid g vertex)) (PreH13 : (ZSimpleGraph.vertex_valid g neighbor)) (PreH14 : (ZSimpleGraph.graph_step g vertex neighbor)) (PreH15 : ¬((call_visited_set neighbor))) (PreH16 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows)) (PreH17 : (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2)) (PreH18 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor call_visited_set)) (PreH19 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set call_visited_set)) ,
  (DFSAdjacencyMatrix2Darray.store_graph matrix g rows)
  ** (DFSAdjacencyMatrix2Darray.visited visited_2 g bind_visited_set)
|--
  EX visited_set2 : (Int -> Prop), EX values2 : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (edge_exists = ((@Znth Int) (neighbor) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ((0 : Int)))) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex (neighbor + 1) visited_set2) ” &&
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X) ” &&
  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2) ” &&
  “ (ZSimpleGraph.visited_values g values2 visited_set2) ”
  &&  (naive_C_Rules.IntPtrArray2.full matrix vertex_count_2 rows)
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 values2)
)

theorem proof_of_dfs_adjacency_matrix_2Darray_entail_wit_6_1 : SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_goal.dfs_adjacency_matrix_2Darray_entail_wit_6_1 := by
  change canonical_dfs_adjacency_matrix_2Darray_entail_wit_6_1
  unfold canonical_dfs_adjacency_matrix_2Darray_entail_wit_6_1
  right
  intro g rows visited_set X matrix vertex_count_2 visited_2 vertex visited_set_2 neighbor edge_exists bind_visited_set H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  have hp:=processed_step g vertex neighbor visited_set_2 bind_visited_set H18 H1 (fun _=>H2)
  have he:visited_extension visited_set bind_visited_set := fun v h=>H1 v (H19 v h)
  have hs:safeExec (Eq bind_visited_set) (dfs_loop g vertex) X := H3
  unfold store_graph visited
  Intros values
  pureIntros
  Exists bind_visited_set values
  rw[H4]
  entailer!

private noncomputable def canonical_dfs_adjacency_matrix_2Darray_entail_wit_6_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (scan_visited_set2 : (Int -> Prop)) (scan_values2 : (List Int)) (neighbor : Int) (edge_exists : Int) ,
forall (PreH1 : (edge_exists = (0 : Int))) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : ((0 : Int) < vertex_count_2)) (PreH4 : (vertex_count_2 < INT_MAX)) (PreH5 : ((0 : Int) <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : ((0 : Int) <= neighbor)) (PreH8 : (neighbor < vertex_count_2)) (PreH9 : (edge_exists = ((@Znth Int) (neighbor) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ((0 : Int))))) (PreH10 : (ZSimpleGraph.vertex_valid g vertex)) (PreH11 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor scan_visited_set2)) (PreH12 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set scan_visited_set2)) (PreH13 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (scan_visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X)) (PreH14 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows)) (PreH15 : (ZSimpleGraph.visited_values g scan_values2 scan_visited_set2)) (PreH16 : (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2)) ,
  (naive_C_Rules.IntPtrArray2.full matrix vertex_count_2 rows)
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 scan_values2)
|--
  EX visited_set2 : (Int -> Prop), EX values2 : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (edge_exists = ((@Znth Int) (neighbor) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ((0 : Int)))) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex (neighbor + 1) visited_set2) ” &&
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X) ” &&
  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2) ” &&
  “ (ZSimpleGraph.visited_values g values2 visited_set2) ”
  &&  (naive_C_Rules.IntPtrArray2.full matrix vertex_count_2 rows)
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 values2)
) ∨
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (vertex_count_2 : Int) (vertex : Int) (scan_visited_set2 : (Int -> Prop)) (scan_values2 : (List Int)) (neighbor : Int) (edge_exists : Int) ,
forall (PreH1 : (edge_exists = (0 : Int))) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : ((0 : Int) < vertex_count_2)) (PreH4 : (vertex_count_2 < INT_MAX)) (PreH5 : ((0 : Int) <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : ((0 : Int) <= neighbor)) (PreH8 : (neighbor < vertex_count_2)) (PreH9 : (edge_exists = ((@Znth Int) (neighbor) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ((0 : Int))))) (PreH10 : (ZSimpleGraph.vertex_valid g vertex)) (PreH11 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor scan_visited_set2)) (PreH12 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set scan_visited_set2)) (PreH13 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (scan_visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X)) (PreH14 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows)) (PreH15 : (ZSimpleGraph.visited_values g scan_values2 scan_visited_set2)) (PreH16 : (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2)) ,
  TT && emp 
|--
  EX visited_set2 : (Int -> Prop),
  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex (neighbor + 1) visited_set2) ” &&
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g scan_values2 visited_set2) ”
  &&  emp
)

theorem proof_of_dfs_adjacency_matrix_2Darray_entail_wit_6_2 : SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_goal.dfs_adjacency_matrix_2Darray_entail_wit_6_2 := by
  change canonical_dfs_adjacency_matrix_2Darray_entail_wit_6_2
  unfold canonical_dfs_adjacency_matrix_2Darray_entail_wit_6_2
  right
  intro g rows visited_set X vertex_count_2 vertex scan_visited_set2 scan_values2 neighbor edge_exists H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16
  have hv:ZSimpleGraph.vertex_valid g neighbor := by change 0≤neighbor ∧ neighbor<ZSimpleGraph.vertex_count g;omega
  have hn:¬ZSimpleGraph.graph_step g vertex neighbor := by
    intro he
    have hb:Znth neighbor (Znth vertex rows []) 0≠0 := (matrix_edge g rows vertex neighbor H14 H10 hv).mpr he
    exact hb (by omega)
  have hp:=processed_step g vertex neighbor scan_visited_set2 scan_visited_set2 H11 (fun _ h=>h) (fun h=>(hn h).elim)
  Exists scan_visited_set2
  entailer!

private noncomputable def canonical_dfs_adjacency_matrix_2Darray_entail_wit_6_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (scan_visited_set2 : (Int -> Prop)) (scan_values2 : (List Int)) (neighbor : Int) (edge_exists : Int) ,
forall (PreH1 : ((Znth neighbor scan_values2 (0 : Int)) ≠ (0 : Int))) (PreH2 : (edge_exists ≠ (0 : Int))) (PreH3 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH4 : ((0 : Int) < vertex_count_2)) (PreH5 : (vertex_count_2 < INT_MAX)) (PreH6 : ((0 : Int) <= vertex)) (PreH7 : (vertex < vertex_count_2)) (PreH8 : ((0 : Int) <= neighbor)) (PreH9 : (neighbor < vertex_count_2)) (PreH10 : (edge_exists = ((@Znth Int) (neighbor) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ((0 : Int))))) (PreH11 : (ZSimpleGraph.vertex_valid g vertex)) (PreH12 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor scan_visited_set2)) (PreH13 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set scan_visited_set2)) (PreH14 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (scan_visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X)) (PreH15 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows)) (PreH16 : (ZSimpleGraph.visited_values g scan_values2 scan_visited_set2)) (PreH17 : (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2)) ,
  (naive_C_Rules.IntArray.full visited_2 vertex_count_2 scan_values2)
  ** (naive_C_Rules.IntPtrArray2.full matrix vertex_count_2 rows)
|--
  EX visited_set2 : (Int -> Prop), EX values2 : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (edge_exists = ((@Znth Int) (neighbor) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ((0 : Int)))) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex (neighbor + 1) visited_set2) ” &&
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X) ” &&
  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2) ” &&
  “ (ZSimpleGraph.visited_values g values2 visited_set2) ”
  &&  (naive_C_Rules.IntPtrArray2.full matrix vertex_count_2 rows)
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 values2)
) ∨
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (vertex_count_2 : Int) (vertex : Int) (scan_visited_set2 : (Int -> Prop)) (scan_values2 : (List Int)) (neighbor : Int) (edge_exists : Int) ,
forall (PreH1 : ((Znth neighbor scan_values2 (0 : Int)) ≠ (0 : Int))) (PreH2 : (edge_exists ≠ (0 : Int))) (PreH3 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH4 : ((0 : Int) < vertex_count_2)) (PreH5 : (vertex_count_2 < INT_MAX)) (PreH6 : ((0 : Int) <= vertex)) (PreH7 : (vertex < vertex_count_2)) (PreH8 : ((0 : Int) <= neighbor)) (PreH9 : (neighbor < vertex_count_2)) (PreH10 : (edge_exists = ((@Znth Int) (neighbor) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ((0 : Int))))) (PreH11 : (ZSimpleGraph.vertex_valid g vertex)) (PreH12 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor scan_visited_set2)) (PreH13 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set scan_visited_set2)) (PreH14 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (scan_visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X)) (PreH15 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows)) (PreH16 : (ZSimpleGraph.visited_values g scan_values2 scan_visited_set2)) (PreH17 : (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2)) ,
  TT && emp 
|--
  EX visited_set2 : (Int -> Prop),
  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex (neighbor + 1) visited_set2) ” &&
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g scan_values2 visited_set2) ”
  &&  emp
)

theorem proof_of_dfs_adjacency_matrix_2Darray_entail_wit_6_3 : SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_goal.dfs_adjacency_matrix_2Darray_entail_wit_6_3 := by
  change canonical_dfs_adjacency_matrix_2Darray_entail_wit_6_3
  unfold canonical_dfs_adjacency_matrix_2Darray_entail_wit_6_3
  right
  intro g rows visited_set X vertex_count_2 vertex scan_visited_set2 scan_values2 neighbor edge_exists H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  have hv:ZSimpleGraph.vertex_valid g neighbor := by change 0≤neighbor ∧ neighbor<ZSimpleGraph.vertex_count g;omega
  have hn:scan_visited_set2 neighbor := (visited_bit g scan_values2 scan_visited_set2 neighbor H16 hv).mp H1
  have hp:=processed_step g vertex neighbor scan_visited_set2 scan_visited_set2 H12 (fun _ h=>h) (fun _=>hn)
  Exists scan_visited_set2
  entailer!

private noncomputable def canonical_dfs_adjacency_matrix_2Darray_entail_wit_7 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (visited_set2 : (Int -> Prop)) (values2 : (List Int)) (neighbor : Int) (edge_exists : Int) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : ((0 : Int) <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : ((0 : Int) <= neighbor)) (PreH7 : (neighbor < vertex_count_2)) (PreH8 : (edge_exists = ((@Znth Int) (neighbor) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ((0 : Int))))) (PreH9 : (ZSimpleGraph.vertex_valid g vertex)) (PreH10 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex (neighbor + 1) visited_set2)) (PreH11 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set2)) (PreH12 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X)) (PreH13 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows)) (PreH14 : (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2)) (PreH15 : (ZSimpleGraph.visited_values g values2 visited_set2)) ,
  (naive_C_Rules.IntPtrArray2.full matrix vertex_count_2 rows)
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 values2)
|--
  EX visited_set1 : (Int -> Prop), EX values1 : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ ((0 : Int) <= (neighbor + 1)) ” &&
  “ ((neighbor + 1) <= vertex_count_2) ” &&
  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex (neighbor + 1) visited_set1) ” &&
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set1) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X) ” &&
  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2) ” &&
  “ (ZSimpleGraph.visited_values g values1 visited_set1) ”
  &&  (naive_C_Rules.IntPtrArray2.full matrix vertex_count_2 rows)
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 values1)
) ∨
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (vertex_count_2 : Int) (vertex : Int) (visited_set2 : (Int -> Prop)) (values2 : (List Int)) (neighbor : Int) (edge_exists : Int) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : ((0 : Int) <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : ((0 : Int) <= neighbor)) (PreH7 : (neighbor < vertex_count_2)) (PreH8 : (edge_exists = ((@Znth Int) (neighbor) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ((0 : Int))))) (PreH9 : (ZSimpleGraph.vertex_valid g vertex)) (PreH10 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex (neighbor + 1) visited_set2)) (PreH11 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set2)) (PreH12 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X)) (PreH13 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows)) (PreH14 : (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2)) (PreH15 : (ZSimpleGraph.visited_values g values2 visited_set2)) ,
  TT && emp 
|--
  EX visited_set1 : (Int -> Prop),
  “ ((0 : Int) <= (neighbor + 1)) ” &&
  “ ((neighbor + 1) <= (ZSimpleGraph.vertex_count (g))) ” &&
  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex (neighbor + 1) visited_set1) ” &&
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set1) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g values2 visited_set1) ”
  &&  emp
)

theorem proof_of_dfs_adjacency_matrix_2Darray_entail_wit_7 : SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_goal.dfs_adjacency_matrix_2Darray_entail_wit_7 := by
  change canonical_dfs_adjacency_matrix_2Darray_entail_wit_7
  unfold canonical_dfs_adjacency_matrix_2Darray_entail_wit_7
  right
  intro g rows visited_set X vertex_count_2 vertex visited_set2 values2 neighbor edge_exists H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
  Exists visited_set2
  entailer!

private noncomputable def canonical_dfs_adjacency_matrix_2Darray_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (visited_set1 : (Int -> Prop)) (values1 : (List Int)) (neighbor : Int) ,
forall (PreH1 : (neighbor >= vertex_count_2)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : ((0 : Int) < vertex_count_2)) (PreH4 : (vertex_count_2 < INT_MAX)) (PreH5 : ((0 : Int) <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex)) (PreH8 : ((0 : Int) <= neighbor)) (PreH9 : (neighbor <= vertex_count_2)) (PreH10 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor visited_set1)) (PreH11 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set1)) (PreH12 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X)) (PreH13 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows)) (PreH14 : (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2)) (PreH15 : (ZSimpleGraph.visited_values g values1 visited_set1)) ,
  (naive_C_Rules.IntPtrArray2.full matrix vertex_count_2 rows)
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 values1)
|--
  EX low_visited_set : (Int -> Prop),
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set low_visited_set) ” &&
  “ (low_visited_set vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (low_visited_set)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit) ( Unit.unit )) X) ”
  &&  (DFSAdjacencyMatrix2Darray.store_graph matrix g rows)
  ** (DFSAdjacencyMatrix2Darray.visited visited_2 g low_visited_set)
) ∨
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (visited_set1 : (Int -> Prop)) (values1 : (List Int)) (neighbor : Int) ,
forall (PreH1 : (neighbor >= vertex_count_2)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : ((0 : Int) < vertex_count_2)) (PreH4 : (vertex_count_2 < INT_MAX)) (PreH5 : ((0 : Int) <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex)) (PreH8 : ((0 : Int) <= neighbor)) (PreH9 : (neighbor <= vertex_count_2)) (PreH10 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor visited_set1)) (PreH11 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set1)) (PreH12 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X)) (PreH13 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows)) (PreH14 : (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2)) (PreH15 : (ZSimpleGraph.visited_values g values1 visited_set1)) ,
  (naive_C_Rules.IntPtrArray2.full matrix vertex_count_2 rows)
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 values1)
|--
  EX low_visited_set : (Int -> Prop),
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set low_visited_set) ” &&
  “ (low_visited_set vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (low_visited_set)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit) ( Unit.unit )) X) ”
  &&  (DFSAdjacencyMatrix2Darray.store_graph matrix g rows)
  ** (DFSAdjacencyMatrix2Darray.visited visited_2 g low_visited_set)
)

theorem proof_of_dfs_adjacency_matrix_2Darray_return_wit_1 : SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_goal.dfs_adjacency_matrix_2Darray_return_wit_1 := by
  change canonical_dfs_adjacency_matrix_2Darray_return_wit_1
  unfold canonical_dfs_adjacency_matrix_2Darray_return_wit_1
  right
  intro g rows visited_set X matrix vertex_count_2 visited_2 vertex visited_set1 values1 neighbor H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
  have hc:∀v,ZSimpleGraph.graph_step g vertex v→visited_set1 v := by
    intro v hv
    have hb:0≤v ∧ v<ZSimpleGraph.vertex_count g := hv.2.1
    exact H10.2 v ⟨hb.1,by omega⟩ hv
  have hs:=safe_exit g vertex visited_set1 X H12 hc
  have hu:=H10.1
  Exists visited_set1
  unfold store_graph visited
  Exists values1
  rw[←H2]
  entailer!

private noncomputable def canonical_dfs_adjacency_matrix_2Darray_low_level_spec_entail_bind_spec : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
forall (B : Type) (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (c : (Unit -> ( MonadLib.StateRelMonad.M  (Int -> Prop) (B)))) (X : ((B) -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) ,
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) (B)) ((@Eq (Int -> Prop)) (visited_set)) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit (B)) ((DFSAdjacencyMatrix2Darray.dfs_program (g) (vertex))) (c)) X) ”
  &&  (DFSAdjacencyMatrix2Darray.store_graph matrix g rows)
  ** (DFSAdjacencyMatrix2Darray.visited visited_2 g visited_set))
|--
  EX g_2 : G,
  EX rows_2 : (List (List Int)),
  EX visited_set_2 : (Int -> Prop),
  EX X_2 : (Unit -> ((Int -> Prop) -> Prop)),
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g_2))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g_2 vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set_2)) (DFSAdjacencyMatrix2Darray.dfs_program (g_2) (vertex)) X_2) ”
  &&  (DFSAdjacencyMatrix2Darray.store_graph matrix g_2 rows_2)
  ** (DFSAdjacencyMatrix2Darray.visited visited_2 g_2 visited_set_2))
  **
  (  (EX low_visited_set : (Int -> Prop),
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set_2 low_visited_set) ” &&
  “ (low_visited_set vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (low_visited_set)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit) ( Unit.unit )) X_2) ”
  &&  (DFSAdjacencyMatrix2Darray.store_graph matrix g_2 rows_2)
  ** (DFSAdjacencyMatrix2Darray.visited visited_2 g_2 low_visited_set))
  -*
  (EX bind_visited_set : (Int -> Prop),
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set bind_visited_set) ” &&
  “ (bind_visited_set vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) (B)) ((@Eq (Int -> Prop)) (bind_visited_set)) ((@applyf Unit ( MonadLib.StateRelMonad.M  (Int -> Prop) (B))) (c) ( Unit.unit )) X) ”
  &&  (DFSAdjacencyMatrix2Darray.store_graph matrix g rows)
  ** (DFSAdjacencyMatrix2Darray.visited visited_2 g bind_visited_set)))

theorem proof_of_dfs_adjacency_matrix_2Darray_low_level_spec_entail_bind_spec : SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_goal.dfs_adjacency_matrix_2Darray_low_level_spec_entail_bind_spec := by
  change canonical_dfs_adjacency_matrix_2Darray_low_level_spec_entail_bind_spec
  unfold canonical_dfs_adjacency_matrix_2Darray_low_level_spec_entail_bind_spec
  intro B g rows visited_set c X matrix vertex_count_2 visited_2 vertex
  pureIntros
  have hh:safeExec (Eq visited_set) (MonadLib.StateRelMonad.bind (dfs_program g vertex) c) X := by assumption
  rcases safeExec_bind (dfs_program g vertex) c (Eq visited_set) X hh with ⟨Y,hy,hcont⟩
  Exists g rows visited_set Y
  entailer!
  apply Automation.apply_sepcon_adjoint_rule
  Intros low
  pureIntros
  have hr:safeExec (Eq low) (ret ()) Y := by assumption
  have hs:=hcont (Eq low) () hr
  Exists low
  entailer_with (exact hs)

private noncomputable def canonical_dfs_adjacency_matrix_2Darray_low_level_spec_entail_high_level_spec : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
forall (g : G) (initial_visited_set : (Int -> Prop)) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) ,
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (DFSAdjacencyMatrix2Darray.empty_visited initial_visited_set) ”
  &&  (DFSAdjacencyMatrix2Darray.graph matrix g)
  ** (DFSAdjacencyMatrix2Darray.visited visited_2 g initial_visited_set))
|--
  EX g_2 : G,
  EX rows : (List (List Int)),
  EX visited_set : (Int -> Prop),
  EX X : (Unit -> ((Int -> Prop) -> Prop)),
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g_2))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g_2 vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyMatrix2Darray.dfs_program (g_2) (vertex)) X) ”
  &&  (DFSAdjacencyMatrix2Darray.store_graph matrix g_2 rows)
  ** (DFSAdjacencyMatrix2Darray.visited visited_2 g_2 visited_set))
  **
  (  (EX low_visited_set : (Int -> Prop),
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set low_visited_set) ” &&
  “ (low_visited_set vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (low_visited_set)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit) ( Unit.unit )) X) ”
  &&  (DFSAdjacencyMatrix2Darray.store_graph matrix g_2 rows)
  ** (DFSAdjacencyMatrix2Darray.visited visited_2 g_2 low_visited_set))
  -*
  (EX high_visited_set : (Int -> Prop),
  “ forall (v : Int), ((high_visited_set v) -> (DFSAdjacencyMatrix2Darray.graph_reachable g vertex v)) ” &&
  “ forall (v : Int), ((DFSAdjacencyMatrix2Darray.graph_reachable g vertex v) -> (high_visited_set v)) ”
  &&  (DFSAdjacencyMatrix2Darray.graph matrix g)
  ** (DFSAdjacencyMatrix2Darray.visited visited_2 g high_visited_set)))

theorem proof_of_dfs_adjacency_matrix_2Darray_low_level_spec_entail_high_level_spec : SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_goal.dfs_adjacency_matrix_2Darray_low_level_spec_entail_high_level_spec := by
  change canonical_dfs_adjacency_matrix_2Darray_low_level_spec_entail_high_level_spec
  unfold canonical_dfs_adjacency_matrix_2Darray_low_level_spec_entail_high_level_spec
  intro g initial_visited_set matrix vertex_count_2 visited_2 vertex
  pureIntros
  unfold graph
  Intros rows
  let Y:=result_state (Eq initial_visited_set) (dfs_program g vertex)
  have hy:safeExec (Eq initial_visited_set) (dfs_program g vertex) Y := safeExec_result_state _ _ ⟨initial_visited_set,rfl⟩
  Exists g rows initial_visited_set Y
  entailer!
  apply Automation.apply_sepcon_adjoint_rule
  Intros low
  pureIntros
  have hr:safeExec (Eq low) (ret ()) Y := by assumption
  have he:empty_visited initial_visited_set := by assumption
  have hh:=safe_result_reachable g vertex initial_visited_set low he hr
  have hf:∀v,low v→graph_reachable g vertex v := fun v h=>(hh v).mp h
  have hb:∀v,graph_reachable g vertex v→low v := fun v h=>(hh v).mpr h
  Exists low rows
  entailer!

end SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_proof_manual
