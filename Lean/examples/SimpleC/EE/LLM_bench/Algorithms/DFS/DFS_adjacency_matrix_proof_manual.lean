import SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



open MonadLib.StateRelMonad
open DFSAdjacencyMatrix

open SimpleC.EE.QCP_demos_LLM

private noncomputable def canonical_dfs_adjacency_matrix_safety_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (visited_set1 : (Int -> Prop)) (values1 : (List Int)) (neighbor : Int) ,
forall (PreH1 : (neighbor < vertex_count_2)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : ((0 : Int) < vertex_count_2)) (PreH4 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH5 : ((0 : Int) <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex)) (PreH8 : ((0 : Int) <= neighbor)) (PreH9 : (neighbor <= vertex_count_2)) (PreH10 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1)) (PreH11 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1)) (PreH12 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X)) (PreH13 : (ZSimpleGraph.visited_values g values1 visited_set1)) ,
  ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "visited" ) )) # Ptr |-> (visited_2))
  ** ((( &( "vertex_count" ) )) # Int |-> (vertex_count_2))
  ** ((( &( "vertex" ) )) # Int |-> (vertex))
  ** ((( &( "neighbor" ) )) # Int |-> (neighbor))
  ** (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 values1)
|--
  “ (((vertex * vertex_count_2) + neighbor) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((vertex * vertex_count_2) + neighbor)) ”
) ∨
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (visited_set1 : (Int -> Prop)) (values1 : (List Int)) (neighbor : Int) ,
forall (PreH1 : (neighbor < vertex_count_2)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : ((0 : Int) < vertex_count_2)) (PreH4 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH5 : ((0 : Int) <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex)) (PreH8 : ((0 : Int) <= neighbor)) (PreH9 : (neighbor <= vertex_count_2)) (PreH10 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1)) (PreH11 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1)) (PreH12 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X)) (PreH13 : (ZSimpleGraph.visited_values g values1 visited_set1)) ,
  ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "visited" ) )) # Ptr |-> (visited_2))
  ** ((( &( "vertex_count" ) )) # Int |-> (vertex_count_2))
  ** ((( &( "vertex" ) )) # Int |-> (vertex))
  ** ((( &( "neighbor" ) )) # Int |-> (neighbor))
  ** (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 values1)
|--
  “ (((vertex * vertex_count_2) + neighbor) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((vertex * vertex_count_2) + neighbor)) ”
)

theorem proof_of_dfs_adjacency_matrix_safety_wit_3 : SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_goal.dfs_adjacency_matrix_safety_wit_3 := by
  change canonical_dfs_adjacency_matrix_safety_wit_3
  unfold canonical_dfs_adjacency_matrix_safety_wit_3
  right
  intro g rows visited_set X matrix vertex_count_2 visited_2 vertex visited_set1 values1 neighbor H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13
  have hb:=address_bounds vertex_count_2 vertex neighbor H3 ⟨H5,H6⟩ ⟨H8,H1⟩
  have hu:vertex*vertex_count_2+neighbor≤INT_MAX := by omega
  have hl:INT_MIN≤vertex*vertex_count_2+neighbor := by change -2147483648≤_;omega
  intro state hh
  exact ⟨hu,hl⟩

private noncomputable def canonical_dfs_adjacency_matrix_safety_wit_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (visited_set1 : (Int -> Prop)) (values1 : (List Int)) (neighbor : Int) ,
forall (PreH1 : (neighbor < vertex_count_2)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : ((0 : Int) < vertex_count_2)) (PreH4 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH5 : ((0 : Int) <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex)) (PreH8 : ((0 : Int) <= neighbor)) (PreH9 : (neighbor <= vertex_count_2)) (PreH10 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1)) (PreH11 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1)) (PreH12 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X)) (PreH13 : (ZSimpleGraph.visited_values g values1 visited_set1)) ,
  ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "visited" ) )) # Ptr |-> (visited_2))
  ** ((( &( "vertex_count" ) )) # Int |-> (vertex_count_2))
  ** ((( &( "vertex" ) )) # Int |-> (vertex))
  ** ((( &( "neighbor" ) )) # Int |-> (neighbor))
  ** (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 values1)
|--
  “ ((vertex * vertex_count_2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (vertex * vertex_count_2)) ”
) ∨
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (visited_set1 : (Int -> Prop)) (values1 : (List Int)) (neighbor : Int) ,
forall (PreH1 : (neighbor < vertex_count_2)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : ((0 : Int) < vertex_count_2)) (PreH4 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH5 : ((0 : Int) <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex)) (PreH8 : ((0 : Int) <= neighbor)) (PreH9 : (neighbor <= vertex_count_2)) (PreH10 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1)) (PreH11 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1)) (PreH12 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X)) (PreH13 : (ZSimpleGraph.visited_values g values1 visited_set1)) ,
  ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "visited" ) )) # Ptr |-> (visited_2))
  ** ((( &( "vertex_count" ) )) # Int |-> (vertex_count_2))
  ** ((( &( "vertex" ) )) # Int |-> (vertex))
  ** ((( &( "neighbor" ) )) # Int |-> (neighbor))
  ** (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 values1)
|--
  “ ((vertex * vertex_count_2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (vertex * vertex_count_2)) ”
)

theorem proof_of_dfs_adjacency_matrix_safety_wit_4 : SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_goal.dfs_adjacency_matrix_safety_wit_4 := by
  change canonical_dfs_adjacency_matrix_safety_wit_4
  unfold canonical_dfs_adjacency_matrix_safety_wit_4
  right
  intro g rows visited_set X matrix vertex_count_2 visited_2 vertex visited_set1 values1 neighbor H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13
  have hb:=address_bounds vertex_count_2 vertex neighbor H3 ⟨H5,H6⟩ ⟨H8,H1⟩
  have hu:vertex*vertex_count_2≤INT_MAX := by omega
  have hl:INT_MIN≤vertex*vertex_count_2 := by change -2147483648≤_;omega
  intro state hh
  exact ⟨hu,hl⟩

private noncomputable def canonical_dfs_adjacency_matrix_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex)) (PreH5 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyMatrix.dfs_program (g) (vertex)) X)) ,
  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (DFSAdjacencyMatrix.visited visited_2 g visited_set)
|--
  EX values : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ ((vertex_count_2 * vertex_count_2) < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyMatrix.dfs_program (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g values visited_set) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 values)
) ∨
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex)) (PreH5 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyMatrix.dfs_program (g) (vertex)) X)) ,
  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (DFSAdjacencyMatrix.visited visited_2 g visited_set)
|--
  EX values : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ ((vertex_count_2 * vertex_count_2) < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyMatrix.dfs_program (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g values visited_set) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 values)
)

theorem proof_of_dfs_adjacency_matrix_entail_wit_1 : SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_goal.dfs_adjacency_matrix_entail_wit_1 := by
  change canonical_dfs_adjacency_matrix_entail_wit_1
  unfold canonical_dfs_adjacency_matrix_entail_wit_1
  right
  intro g rows visited_set X matrix vertex_count_2 visited_2 vertex H1 H2 H3 H4 H5
  dsimp only[visited,DFS_adjacency_matrix_2Darray_lib.DFSAdjacencyMatrix2Darray.visited]
  Intros values
  have hv:0≤vertex ∧ vertex<vertex_count_2 := by rw[H1];exact H4
  rw[H1]
  Exists values
  entailer!

private noncomputable def canonical_dfs_adjacency_matrix_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (values : (List Int)) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH4 : ((0 : Int) <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : (ZSimpleGraph.vertex_valid g vertex)) (PreH7 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyMatrix.dfs_program (g) (vertex)) X)) (PreH8 : (ZSimpleGraph.visited_values g values visited_set)) ,
  (naive_C_Rules.IntArray.full visited_2 vertex_count_2 ((@replace_Znth Int) (vertex) (1) (values)))
  ** (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
|--
  EX visited_set1 : (Int -> Prop), EX values1 : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ ((vertex_count_2 * vertex_count_2) < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= vertex_count_2) ” &&
  “ (DFSAdjacencyMatrix.processed_neighbors g vertex (0 : Int) visited_set1) ” &&
  “ (DFSAdjacencyMatrix.visited_extension visited_set visited_set1) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g values1 visited_set1) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 values1)
) ∨
(
forall (g : G) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (vertex_count_2 : Int) (vertex : Int) (values : (List Int)) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH4 : ((0 : Int) <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : (ZSimpleGraph.vertex_valid g vertex)) (PreH7 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyMatrix.dfs_program (g) (vertex)) X)) (PreH8 : (ZSimpleGraph.visited_values g values visited_set)) ,
  TT && emp 
|--
  EX visited_set1 : (Int -> Prop),
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (ZSimpleGraph.vertex_count (g))) ” &&
  “ (DFSAdjacencyMatrix.processed_neighbors g vertex (0 : Int) visited_set1) ” &&
  “ (DFSAdjacencyMatrix.visited_extension visited_set visited_set1) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g ((@replace_Znth Int) (vertex) (1) (values)) visited_set1) ”
  &&  emp
)

theorem proof_of_dfs_adjacency_matrix_entail_wit_2 : SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_goal.dfs_adjacency_matrix_entail_wit_2 := by
  change canonical_dfs_adjacency_matrix_entail_wit_2
  unfold canonical_dfs_adjacency_matrix_entail_wit_2
  right
  intro g visited_set X vertex_count_2 vertex values H1 H2 H3 H4 H5 H6 H7 H8
  let entered:=fun v=>visited_set v ∨ v=vertex
  have hv:=ZSimpleGraph.visited_after g values visited_set vertex H8 H6
  have hs:=safe_enter g vertex visited_set X H7
  have hp:processed_neighbors g vertex 0 entered := ⟨Or.inr rfl,by intro v h;omega⟩
  have he:visited_extension visited_set entered := fun _ h=>Or.inl h
  Exists entered
  entailer!

private noncomputable def canonical_dfs_adjacency_matrix_entail_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (visited_set1 : (Int -> Prop)) (values1 : (List Int)) (neighbor : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth neighbor values1 (0 : Int)) = (0 : Int))) (PreH2 : (((@Znth Int) (neighbor) ((Znth vertex rows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH3 : (DFSAdjacencyMatrix.adjacency_matrix_model g rows)) (PreH4 : (neighbor < vertex_count_2)) (PreH5 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH6 : ((0 : Int) < vertex_count_2)) (PreH7 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH8 : ((0 : Int) <= vertex)) (PreH9 : (vertex < vertex_count_2)) (PreH10 : (ZSimpleGraph.vertex_valid g vertex)) (PreH11 : ((0 : Int) <= neighbor)) (PreH12 : (neighbor <= vertex_count_2)) (PreH13 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1)) (PreH14 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1)) (PreH15 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X)) (PreH16 : (ZSimpleGraph.visited_values g values1 visited_set1)) ,
  (naive_C_Rules.IntArray.full visited_2 vertex_count_2 values1)
  ** (((matrix + (((vertex * vertex_count_2) + neighbor) * sizeof(INT)))) # Int |-> (((@Znth Int) (neighbor) ((Znth vertex rows __default)) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i (matrix + ((vertex * vertex_count_2) * sizeof(INT))) neighbor (0 : Int) vertex_count_2 (Znth vertex rows __default))
  ** (naive_C_Rules.IntArray2.missing_i matrix vertex (0 : Int) vertex_count_2 vertex_count_2 rows)
|--
  EX call_visited_set : (Int -> Prop),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ ((vertex_count_2 * vertex_count_2) < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (ZSimpleGraph.vertex_valid g neighbor) ” &&
  “ (ZSimpleGraph.graph_step g vertex neighbor) ” &&
  “ ¬((call_visited_set neighbor)) ” &&
  “ (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor call_visited_set) ” &&
  “ (DFSAdjacencyMatrix.visited_extension visited_set call_visited_set) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (call_visited_set)) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit Unit) ((DFSAdjacencyMatrix.dfs_program (g) (neighbor))) ((DFSAdjacencyMatrix.dfs_continue (g) (vertex)))) X) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (DFSAdjacencyMatrix.visited visited_2 g call_visited_set)
) ∨
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (visited_set1 : (Int -> Prop)) (values1 : (List Int)) (neighbor : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (neighbor) ((Znth vertex rows __default)) ((0 : Int))) <= INT_MAX)) (PreH2 : (((@Znth Int) (neighbor) ((Znth vertex rows __default)) ((0 : Int))) >= INT_MIN)) (PreH3 : ((Znth neighbor values1 (0 : Int)) = (0 : Int))) (PreH4 : (((@Znth Int) (neighbor) ((Znth vertex rows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH5 : (DFSAdjacencyMatrix.adjacency_matrix_model g rows)) (PreH6 : (neighbor < vertex_count_2)) (PreH7 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH8 : ((0 : Int) < vertex_count_2)) (PreH9 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH10 : ((0 : Int) <= vertex)) (PreH11 : (vertex < vertex_count_2)) (PreH12 : (ZSimpleGraph.vertex_valid g vertex)) (PreH13 : ((0 : Int) <= neighbor)) (PreH14 : (neighbor <= vertex_count_2)) (PreH15 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1)) (PreH16 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X)) (PreH18 : (ZSimpleGraph.visited_values g values1 visited_set1)) ,
  (naive_C_Rules.IntArray.full visited_2 vertex_count_2 values1)
  ** (((matrix + (((vertex * vertex_count_2) + neighbor) * sizeof(INT)))) # Int |-> (((@Znth Int) (neighbor) ((Znth vertex rows __default)) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i (matrix + ((vertex * vertex_count_2) * sizeof(INT))) neighbor (0 : Int) vertex_count_2 (Znth vertex rows __default))
  ** (naive_C_Rules.IntArray2.missing_i matrix vertex (0 : Int) vertex_count_2 vertex_count_2 rows)
|--
  EX call_visited_set : (Int -> Prop),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ ((vertex_count_2 * vertex_count_2) < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (ZSimpleGraph.vertex_valid g neighbor) ” &&
  “ (ZSimpleGraph.graph_step g vertex neighbor) ” &&
  “ ¬((call_visited_set neighbor)) ” &&
  “ (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor call_visited_set) ” &&
  “ (DFSAdjacencyMatrix.visited_extension visited_set call_visited_set) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (call_visited_set)) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit Unit) ((DFSAdjacencyMatrix.dfs_program (g) (neighbor))) ((DFSAdjacencyMatrix.dfs_continue (g) (vertex)))) X) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (DFSAdjacencyMatrix.visited visited_2 g call_visited_set)
)

theorem proof_of_dfs_adjacency_matrix_entail_wit_3 : SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_goal.dfs_adjacency_matrix_entail_wit_3 := by
  change canonical_dfs_adjacency_matrix_entail_wit_3
  unfold canonical_dfs_adjacency_matrix_entail_wit_3
  right
  intro g rows visited_set X matrix vertex_count_2 visited_2 vertex visited_set1 values1 neighbor __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  have hv:ZSimpleGraph.vertex_valid g neighbor := by change 0≤neighbor ∧ neighbor<ZSimpleGraph.vertex_count g;omega
  have hlen:Zlength rows=ZSimpleGraph.vertex_count g := ((model_equiv g rows).mp H5).2.1
  have hu:0≤vertex ∧ vertex<Zlength rows := by rw[hlen];exact H12
  have hread:=Znth_indep rows vertex __default [] hu
  have he:ZSimpleGraph.graph_step g vertex neighbor := (matrix_edge g rows vertex neighbor H5 H12 hv).mp (by rw[←hread];exact H4)
  have hn:¬visited_set1 neighbor := by intro h;exact (visited_bit g values1 visited_set1 neighbor H18 hv).mpr h H3
  have hs:=safe_call g vertex neighbor visited_set1 X H17 he hn
  sep_apply (restore_cell matrix vertex_count_2 vertex neighbor rows __default ⟨H10,H11⟩ ⟨H13,H6⟩)
  Exists visited_set1
  dsimp only[visited,DFS_adjacency_matrix_2Darray_lib.DFSAdjacencyMatrix2Darray.visited,GraphMatrixFlat.store_graph]
  Exists values1
  rw[←H7]
  entailer!

private noncomputable def canonical_dfs_adjacency_matrix_entail_wit_4_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (visited_set_2 : (Int -> Prop)) (neighbor : Int) (bind_visited_set : (Int -> Prop)) ,
forall (PreH1 : (DFSAdjacencyMatrix.visited_extension visited_set_2 bind_visited_set)) (PreH2 : (bind_visited_set neighbor)) (PreH3 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (bind_visited_set)) ((@applyf Unit ( MonadLib.StateRelMonad.M  (Int -> Prop) Unit)) ((DFSAdjacencyMatrix.dfs_continue (g) (vertex))) ( Unit.unit )) X)) (PreH4 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH5 : ((0 : Int) < vertex_count_2)) (PreH6 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH7 : ((0 : Int) <= vertex)) (PreH8 : (vertex < vertex_count_2)) (PreH9 : ((0 : Int) <= neighbor)) (PreH10 : (neighbor < vertex_count_2)) (PreH11 : (ZSimpleGraph.vertex_valid g vertex)) (PreH12 : (ZSimpleGraph.vertex_valid g neighbor)) (PreH13 : (ZSimpleGraph.graph_step g vertex neighbor)) (PreH14 : ¬((visited_set_2 neighbor))) (PreH15 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set_2)) (PreH16 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set_2)) ,
  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (DFSAdjacencyMatrix.visited visited_2 g bind_visited_set)
|--
  EX visited_set2 : (Int -> Prop), EX values2 : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ ((vertex_count_2 * vertex_count_2) < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (DFSAdjacencyMatrix.processed_neighbors g vertex (neighbor + 1) visited_set2) ” &&
  “ (DFSAdjacencyMatrix.visited_extension visited_set visited_set2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set2)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g values2 visited_set2) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 values2)
) ∨
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (visited_set_2 : (Int -> Prop)) (neighbor : Int) (bind_visited_set : (Int -> Prop)) ,
forall (PreH1 : (DFSAdjacencyMatrix.visited_extension visited_set_2 bind_visited_set)) (PreH2 : (bind_visited_set neighbor)) (PreH3 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (bind_visited_set)) ((@applyf Unit ( MonadLib.StateRelMonad.M  (Int -> Prop) Unit)) ((DFSAdjacencyMatrix.dfs_continue (g) (vertex))) ( Unit.unit )) X)) (PreH4 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH5 : ((0 : Int) < vertex_count_2)) (PreH6 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH7 : ((0 : Int) <= vertex)) (PreH8 : (vertex < vertex_count_2)) (PreH9 : ((0 : Int) <= neighbor)) (PreH10 : (neighbor < vertex_count_2)) (PreH11 : (ZSimpleGraph.vertex_valid g vertex)) (PreH12 : (ZSimpleGraph.vertex_valid g neighbor)) (PreH13 : (ZSimpleGraph.graph_step g vertex neighbor)) (PreH14 : ¬((visited_set_2 neighbor))) (PreH15 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set_2)) (PreH16 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set_2)) ,
  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (DFSAdjacencyMatrix.visited visited_2 g bind_visited_set)
|--
  EX visited_set2 : (Int -> Prop), EX values2 : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ ((vertex_count_2 * vertex_count_2) < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (DFSAdjacencyMatrix.processed_neighbors g vertex (neighbor + 1) visited_set2) ” &&
  “ (DFSAdjacencyMatrix.visited_extension visited_set visited_set2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set2)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g values2 visited_set2) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 values2)
)

theorem proof_of_dfs_adjacency_matrix_entail_wit_4_1 : SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_goal.dfs_adjacency_matrix_entail_wit_4_1 := by
  change canonical_dfs_adjacency_matrix_entail_wit_4_1
  unfold canonical_dfs_adjacency_matrix_entail_wit_4_1
  right
  intro g rows visited_set X matrix vertex_count_2 visited_2 vertex visited_set_2 neighbor bind_visited_set H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16
  have hp:=processed_step g vertex neighbor visited_set_2 bind_visited_set H15 H1 (fun _=>H2)
  have he:visited_extension visited_set bind_visited_set := fun v h=>H1 v (H16 v h)
  have hs:safeExec (Eq bind_visited_set) (dfs_loop g vertex) X := H3
  dsimp only[visited,DFS_adjacency_matrix_2Darray_lib.DFSAdjacencyMatrix2Darray.visited]
  Intros values
  Exists bind_visited_set values
  rw[H4]
  entailer!

private noncomputable def canonical_dfs_adjacency_matrix_entail_wit_4_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (visited_set1 : (Int -> Prop)) (values1 : (List Int)) (neighbor : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (neighbor) ((Znth vertex rows __default)) ((0 : Int))) = (0 : Int))) (PreH2 : (DFSAdjacencyMatrix.adjacency_matrix_model g rows)) (PreH3 : (neighbor < vertex_count_2)) (PreH4 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH5 : ((0 : Int) < vertex_count_2)) (PreH6 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH7 : ((0 : Int) <= vertex)) (PreH8 : (vertex < vertex_count_2)) (PreH9 : (ZSimpleGraph.vertex_valid g vertex)) (PreH10 : ((0 : Int) <= neighbor)) (PreH11 : (neighbor <= vertex_count_2)) (PreH12 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1)) (PreH13 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1)) (PreH14 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X)) (PreH15 : (ZSimpleGraph.visited_values g values1 visited_set1)) ,
  (((matrix + (((vertex * vertex_count_2) + neighbor) * sizeof(INT)))) # Int |-> (((@Znth Int) (neighbor) ((Znth vertex rows __default)) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i (matrix + ((vertex * vertex_count_2) * sizeof(INT))) neighbor (0 : Int) vertex_count_2 (Znth vertex rows __default))
  ** (naive_C_Rules.IntArray2.missing_i matrix vertex (0 : Int) vertex_count_2 vertex_count_2 rows)
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 values1)
|--
  EX visited_set2 : (Int -> Prop), EX values2 : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ ((vertex_count_2 * vertex_count_2) < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (DFSAdjacencyMatrix.processed_neighbors g vertex (neighbor + 1) visited_set2) ” &&
  “ (DFSAdjacencyMatrix.visited_extension visited_set visited_set2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set2)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g values2 visited_set2) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 values2)
) ∨
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (vertex : Int) (visited_set1 : (Int -> Prop)) (values1 : (List Int)) (neighbor : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (neighbor) ((Znth vertex rows __default)) ((0 : Int))) <= INT_MAX)) (PreH2 : (((@Znth Int) (neighbor) ((Znth vertex rows __default)) ((0 : Int))) >= INT_MIN)) (PreH3 : (((@Znth Int) (neighbor) ((Znth vertex rows __default)) ((0 : Int))) = (0 : Int))) (PreH4 : (DFSAdjacencyMatrix.adjacency_matrix_model g rows)) (PreH5 : (neighbor < vertex_count_2)) (PreH6 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH7 : ((0 : Int) < vertex_count_2)) (PreH8 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH9 : ((0 : Int) <= vertex)) (PreH10 : (vertex < vertex_count_2)) (PreH11 : (ZSimpleGraph.vertex_valid g vertex)) (PreH12 : ((0 : Int) <= neighbor)) (PreH13 : (neighbor <= vertex_count_2)) (PreH14 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1)) (PreH15 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1)) (PreH16 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X)) (PreH17 : (ZSimpleGraph.visited_values g values1 visited_set1)) ,
  (((matrix + (((vertex * vertex_count_2) + neighbor) * sizeof(INT)))) # Int |-> (((@Znth Int) (neighbor) ((Znth vertex rows __default)) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i (matrix + ((vertex * vertex_count_2) * sizeof(INT))) neighbor (0 : Int) vertex_count_2 (Znth vertex rows __default))
  ** (naive_C_Rules.IntArray2.missing_i matrix vertex (0 : Int) vertex_count_2 vertex_count_2 rows)
|--
  EX visited_set2 : (Int -> Prop),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ ((vertex_count_2 * vertex_count_2) < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (DFSAdjacencyMatrix.processed_neighbors g vertex (neighbor + 1) visited_set2) ” &&
  “ (DFSAdjacencyMatrix.visited_extension visited_set visited_set2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set2)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g values1 visited_set2) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
)

theorem proof_of_dfs_adjacency_matrix_entail_wit_4_2 : SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_goal.dfs_adjacency_matrix_entail_wit_4_2 := by
  change canonical_dfs_adjacency_matrix_entail_wit_4_2
  unfold canonical_dfs_adjacency_matrix_entail_wit_4_2
  right
  intro g rows visited_set X matrix vertex_count_2 vertex visited_set1 values1 neighbor __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  have hv:ZSimpleGraph.vertex_valid g neighbor := by change 0≤neighbor ∧ neighbor<ZSimpleGraph.vertex_count g;omega
  have hlen:Zlength rows=ZSimpleGraph.vertex_count g := ((model_equiv g rows).mp H4).2.1
  have hu:0≤vertex ∧ vertex<Zlength rows := by rw[hlen];exact H11
  have hread:=Znth_indep rows vertex __default [] hu
  have hn:¬ZSimpleGraph.graph_step g vertex neighbor := by
    intro he
    have hb:Znth neighbor (Znth vertex rows []) 0≠0 := (matrix_edge g rows vertex neighbor H4 H11 hv).mpr he
    exact hb (by rw[←hread];exact H3)
  have hp:=processed_step g vertex neighbor visited_set1 visited_set1 H14 (fun _ h=>h) (fun h=>(hn h).elim)
  sep_apply (restore_cell matrix vertex_count_2 vertex neighbor rows __default ⟨H9,H10⟩ ⟨H12,H5⟩)
  Exists visited_set1
  unfold GraphMatrixFlat.store_graph
  entailer!

private noncomputable def canonical_dfs_adjacency_matrix_entail_wit_4_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (visited_set1 : (Int -> Prop)) (values1 : (List Int)) (neighbor : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth neighbor values1 (0 : Int)) ≠ (0 : Int))) (PreH2 : (((@Znth Int) (neighbor) ((Znth vertex rows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH3 : (DFSAdjacencyMatrix.adjacency_matrix_model g rows)) (PreH4 : (neighbor < vertex_count_2)) (PreH5 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH6 : ((0 : Int) < vertex_count_2)) (PreH7 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH8 : ((0 : Int) <= vertex)) (PreH9 : (vertex < vertex_count_2)) (PreH10 : (ZSimpleGraph.vertex_valid g vertex)) (PreH11 : ((0 : Int) <= neighbor)) (PreH12 : (neighbor <= vertex_count_2)) (PreH13 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1)) (PreH14 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1)) (PreH15 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X)) (PreH16 : (ZSimpleGraph.visited_values g values1 visited_set1)) ,
  (naive_C_Rules.IntArray.full visited_2 vertex_count_2 values1)
  ** (((matrix + (((vertex * vertex_count_2) + neighbor) * sizeof(INT)))) # Int |-> (((@Znth Int) (neighbor) ((Znth vertex rows __default)) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i (matrix + ((vertex * vertex_count_2) * sizeof(INT))) neighbor (0 : Int) vertex_count_2 (Znth vertex rows __default))
  ** (naive_C_Rules.IntArray2.missing_i matrix vertex (0 : Int) vertex_count_2 vertex_count_2 rows)
|--
  EX visited_set2 : (Int -> Prop), EX values2 : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ ((vertex_count_2 * vertex_count_2) < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (DFSAdjacencyMatrix.processed_neighbors g vertex (neighbor + 1) visited_set2) ” &&
  “ (DFSAdjacencyMatrix.visited_extension visited_set visited_set2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set2)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g values2 visited_set2) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 values2)
) ∨
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (vertex : Int) (visited_set1 : (Int -> Prop)) (values1 : (List Int)) (neighbor : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (neighbor) ((Znth vertex rows __default)) ((0 : Int))) <= INT_MAX)) (PreH2 : (((@Znth Int) (neighbor) ((Znth vertex rows __default)) ((0 : Int))) >= INT_MIN)) (PreH3 : ((Znth neighbor values1 (0 : Int)) ≠ (0 : Int))) (PreH4 : (((@Znth Int) (neighbor) ((Znth vertex rows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH5 : (DFSAdjacencyMatrix.adjacency_matrix_model g rows)) (PreH6 : (neighbor < vertex_count_2)) (PreH7 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH8 : ((0 : Int) < vertex_count_2)) (PreH9 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH10 : ((0 : Int) <= vertex)) (PreH11 : (vertex < vertex_count_2)) (PreH12 : (ZSimpleGraph.vertex_valid g vertex)) (PreH13 : ((0 : Int) <= neighbor)) (PreH14 : (neighbor <= vertex_count_2)) (PreH15 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1)) (PreH16 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X)) (PreH18 : (ZSimpleGraph.visited_values g values1 visited_set1)) ,
  (((matrix + (((vertex * vertex_count_2) + neighbor) * sizeof(INT)))) # Int |-> (((@Znth Int) (neighbor) ((Znth vertex rows __default)) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i (matrix + ((vertex * vertex_count_2) * sizeof(INT))) neighbor (0 : Int) vertex_count_2 (Znth vertex rows __default))
  ** (naive_C_Rules.IntArray2.missing_i matrix vertex (0 : Int) vertex_count_2 vertex_count_2 rows)
|--
  EX visited_set2 : (Int -> Prop),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ ((vertex_count_2 * vertex_count_2) < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (DFSAdjacencyMatrix.processed_neighbors g vertex (neighbor + 1) visited_set2) ” &&
  “ (DFSAdjacencyMatrix.visited_extension visited_set visited_set2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set2)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g values1 visited_set2) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
)

theorem proof_of_dfs_adjacency_matrix_entail_wit_4_3 : SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_goal.dfs_adjacency_matrix_entail_wit_4_3 := by
  change canonical_dfs_adjacency_matrix_entail_wit_4_3
  unfold canonical_dfs_adjacency_matrix_entail_wit_4_3
  right
  intro g rows visited_set X matrix vertex_count_2 vertex visited_set1 values1 neighbor __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  have hv:ZSimpleGraph.vertex_valid g neighbor := by change 0≤neighbor ∧ neighbor<ZSimpleGraph.vertex_count g;omega
  have hn:visited_set1 neighbor := (visited_bit g values1 visited_set1 neighbor H18 hv).mp H3
  have hp:=processed_step g vertex neighbor visited_set1 visited_set1 H15 (fun _ h=>h) (fun _=>hn)
  sep_apply (restore_cell matrix vertex_count_2 vertex neighbor rows __default ⟨H10,H11⟩ ⟨H13,H6⟩)
  Exists visited_set1
  unfold GraphMatrixFlat.store_graph
  entailer!

private noncomputable def canonical_dfs_adjacency_matrix_entail_wit_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (visited_set2 : (Int -> Prop)) (values2 : (List Int)) (neighbor : Int) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH4 : ((0 : Int) <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : ((0 : Int) <= neighbor)) (PreH7 : (neighbor < vertex_count_2)) (PreH8 : (ZSimpleGraph.vertex_valid g vertex)) (PreH9 : (DFSAdjacencyMatrix.processed_neighbors g vertex (neighbor + 1) visited_set2)) (PreH10 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set2)) (PreH11 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set2)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X)) (PreH12 : (ZSimpleGraph.visited_values g values2 visited_set2)) ,
  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 values2)
|--
  EX visited_set1 : (Int -> Prop), EX values1 : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ ((vertex_count_2 * vertex_count_2) < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ ((0 : Int) <= (neighbor + 1)) ” &&
  “ ((neighbor + 1) <= vertex_count_2) ” &&
  “ (DFSAdjacencyMatrix.processed_neighbors g vertex (neighbor + 1) visited_set1) ” &&
  “ (DFSAdjacencyMatrix.visited_extension visited_set visited_set1) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g values1 visited_set1) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 values1)
) ∨
(
forall (g : G) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (vertex_count_2 : Int) (vertex : Int) (visited_set2 : (Int -> Prop)) (values2 : (List Int)) (neighbor : Int) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH4 : ((0 : Int) <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : ((0 : Int) <= neighbor)) (PreH7 : (neighbor < vertex_count_2)) (PreH8 : (ZSimpleGraph.vertex_valid g vertex)) (PreH9 : (DFSAdjacencyMatrix.processed_neighbors g vertex (neighbor + 1) visited_set2)) (PreH10 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set2)) (PreH11 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set2)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X)) (PreH12 : (ZSimpleGraph.visited_values g values2 visited_set2)) ,
  TT && emp 
|--
  EX visited_set1 : (Int -> Prop),
  “ ((0 : Int) <= (neighbor + 1)) ” &&
  “ ((neighbor + 1) <= (ZSimpleGraph.vertex_count (g))) ” &&
  “ (DFSAdjacencyMatrix.processed_neighbors g vertex (neighbor + 1) visited_set1) ” &&
  “ (DFSAdjacencyMatrix.visited_extension visited_set visited_set1) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g values2 visited_set1) ”
  &&  emp
)

theorem proof_of_dfs_adjacency_matrix_entail_wit_5 : SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_goal.dfs_adjacency_matrix_entail_wit_5 := by
  change canonical_dfs_adjacency_matrix_entail_wit_5
  unfold canonical_dfs_adjacency_matrix_entail_wit_5
  right
  intro g visited_set X vertex_count_2 vertex visited_set2 values2 neighbor H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  Exists visited_set2
  entailer!

private noncomputable def canonical_dfs_adjacency_matrix_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (visited_set1 : (Int -> Prop)) (values1 : (List Int)) (neighbor : Int) ,
forall (PreH1 : (neighbor >= vertex_count_2)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : ((0 : Int) < vertex_count_2)) (PreH4 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH5 : ((0 : Int) <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex)) (PreH8 : ((0 : Int) <= neighbor)) (PreH9 : (neighbor <= vertex_count_2)) (PreH10 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1)) (PreH11 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1)) (PreH12 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X)) (PreH13 : (ZSimpleGraph.visited_values g values1 visited_set1)) ,
  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 values1)
|--
  EX low_visited_set : (Int -> Prop),
  “ (DFSAdjacencyMatrix.visited_extension visited_set low_visited_set) ” &&
  “ (low_visited_set vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (low_visited_set)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit) ( Unit.unit )) X) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (DFSAdjacencyMatrix.visited visited_2 g low_visited_set)
) ∨
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (visited_set1 : (Int -> Prop)) (values1 : (List Int)) (neighbor : Int) ,
forall (PreH1 : (neighbor >= vertex_count_2)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : ((0 : Int) < vertex_count_2)) (PreH4 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH5 : ((0 : Int) <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex)) (PreH8 : ((0 : Int) <= neighbor)) (PreH9 : (neighbor <= vertex_count_2)) (PreH10 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1)) (PreH11 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1)) (PreH12 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X)) (PreH13 : (ZSimpleGraph.visited_values g values1 visited_set1)) ,
  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 values1)
|--
  EX low_visited_set : (Int -> Prop),
  “ (DFSAdjacencyMatrix.visited_extension visited_set low_visited_set) ” &&
  “ (low_visited_set vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (low_visited_set)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit) ( Unit.unit )) X) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (DFSAdjacencyMatrix.visited visited_2 g low_visited_set)
)

theorem proof_of_dfs_adjacency_matrix_return_wit_1 : SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_goal.dfs_adjacency_matrix_return_wit_1 := by
  change canonical_dfs_adjacency_matrix_return_wit_1
  unfold canonical_dfs_adjacency_matrix_return_wit_1
  right
  intro g rows visited_set X matrix vertex_count_2 visited_2 vertex visited_set1 values1 neighbor H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13
  have hc:∀v,ZSimpleGraph.graph_step g vertex v→visited_set1 v := by
    intro v hv
    have hb:0≤v ∧ v<ZSimpleGraph.vertex_count g := hv.2.1
    exact H10.2 v ⟨hb.1,by omega⟩ hv
  have hs:=safe_exit g vertex visited_set1 X H12 hc
  have hu:=H10.1
  Exists visited_set1
  dsimp only[visited,DFS_adjacency_matrix_2Darray_lib.DFSAdjacencyMatrix2Darray.visited]
  Exists values1
  rw[←H2]
  entailer!

private noncomputable def canonical_dfs_adjacency_matrix_low_level_spec_entail_bind_spec : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
forall (B : Type) (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (c : (Unit -> ( MonadLib.StateRelMonad.M  (Int -> Prop) (B)))) (X : ((B) -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) ,
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ ((vertex_count_2 * vertex_count_2) < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) (B)) ((@Eq (Int -> Prop)) (visited_set)) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit (B)) ((DFSAdjacencyMatrix.dfs_program (g) (vertex))) (c)) X) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (DFSAdjacencyMatrix.visited visited_2 g visited_set))
|--
  EX g_2 : G,
  EX rows_2 : (List (List Int)),
  EX visited_set_2 : (Int -> Prop),
  EX X_2 : (Unit -> ((Int -> Prop) -> Prop)),
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g_2))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ ((vertex_count_2 * vertex_count_2) < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g_2 vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set_2)) (DFSAdjacencyMatrix.dfs_program (g_2) (vertex)) X_2) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g_2)) matrix rows_2)
  ** (DFSAdjacencyMatrix.visited visited_2 g_2 visited_set_2))
  **
  (  (EX low_visited_set : (Int -> Prop),
  “ (DFSAdjacencyMatrix.visited_extension visited_set_2 low_visited_set) ” &&
  “ (low_visited_set vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (low_visited_set)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit) ( Unit.unit )) X_2) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g_2)) matrix rows_2)
  ** (DFSAdjacencyMatrix.visited visited_2 g_2 low_visited_set))
  -*
  (EX bind_visited_set : (Int -> Prop),
  “ (DFSAdjacencyMatrix.visited_extension visited_set bind_visited_set) ” &&
  “ (bind_visited_set vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) (B)) ((@Eq (Int -> Prop)) (bind_visited_set)) ((@applyf Unit ( MonadLib.StateRelMonad.M  (Int -> Prop) (B))) (c) ( Unit.unit )) X) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (DFSAdjacencyMatrix.visited visited_2 g bind_visited_set)))

theorem proof_of_dfs_adjacency_matrix_low_level_spec_entail_bind_spec : SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_goal.dfs_adjacency_matrix_low_level_spec_entail_bind_spec := by
  change canonical_dfs_adjacency_matrix_low_level_spec_entail_bind_spec
  unfold canonical_dfs_adjacency_matrix_low_level_spec_entail_bind_spec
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

private noncomputable def canonical_dfs_adjacency_matrix_low_level_spec_entail_high_level_spec : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
forall (g : G) (initial_visited_set : (Int -> Prop)) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) ,
  (EX rows_2 : (List (List Int)),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ ((vertex_count_2 * vertex_count_2) < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (DFSAdjacencyMatrix.empty_visited initial_visited_set) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows_2)
  ** (DFSAdjacencyMatrix.visited visited_2 g initial_visited_set))
|--
  EX g_2 : G,
  EX rows : (List (List Int)),
  EX visited_set : (Int -> Prop),
  EX X : (Unit -> ((Int -> Prop) -> Prop)),
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g_2))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ ((vertex_count_2 * vertex_count_2) < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g_2 vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyMatrix.dfs_program (g_2) (vertex)) X) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g_2)) matrix rows)
  ** (DFSAdjacencyMatrix.visited visited_2 g_2 visited_set))
  **
  (  (EX low_visited_set : (Int -> Prop),
  “ (DFSAdjacencyMatrix.visited_extension visited_set low_visited_set) ” &&
  “ (low_visited_set vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (low_visited_set)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit) ( Unit.unit )) X) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g_2)) matrix rows)
  ** (DFSAdjacencyMatrix.visited visited_2 g_2 low_visited_set))
  -*
  (EX high_visited_set : (Int -> Prop), EX rows_3 : (List (List Int)),
  “ forall (v : Int), ((high_visited_set v) -> (DFSAdjacencyMatrix.graph_reachable g vertex v)) ” &&
  “ forall (v : Int), ((DFSAdjacencyMatrix.graph_reachable g vertex v) -> (high_visited_set v)) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows_3)
  ** (DFSAdjacencyMatrix.visited visited_2 g high_visited_set)))

theorem proof_of_dfs_adjacency_matrix_low_level_spec_entail_high_level_spec : SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_goal.dfs_adjacency_matrix_low_level_spec_entail_high_level_spec := by
  change canonical_dfs_adjacency_matrix_low_level_spec_entail_high_level_spec
  unfold canonical_dfs_adjacency_matrix_low_level_spec_entail_high_level_spec
  intro g initial_visited_set matrix vertex_count_2 visited_2 vertex
  pureIntros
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

end SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_proof_manual
