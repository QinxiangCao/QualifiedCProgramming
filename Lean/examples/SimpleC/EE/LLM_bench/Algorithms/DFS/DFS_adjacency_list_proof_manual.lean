import SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_list_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_list_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_list_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



open MonadLib.StateRelMonad
open DFSAdjacencyList

private noncomputable def canonical_dfs_adjacency_list_entail_wit_1 : Prop :=
  letI : CEnv := DFS_adjacency_list_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex)) (PreH5 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyList.dfs_program (g) (vertex)) X)) ,
  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows)
  ** (DFSAdjacencyList.visited visited_2 g visited_set)
|--
  EX values : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyList.dfs_program (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g values visited_set) ”
  &&  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows)
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 values)
) ∨
(
forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex)) (PreH5 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyList.dfs_program (g) (vertex)) X)) ,
  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows)
  ** (DFSAdjacencyList.visited visited_2 g visited_set)
|--
  EX values : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyList.dfs_program (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g values visited_set) ”
  &&  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows)
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 values)
)

theorem proof_of_dfs_adjacency_list_entail_wit_1 : SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_list_goal.dfs_adjacency_list_entail_wit_1 := by
  change canonical_dfs_adjacency_list_entail_wit_1
  unfold canonical_dfs_adjacency_list_entail_wit_1
  letI : CEnv := DFS_adjacency_list_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  right
  intro g row_ptrs node_addrs rows visited_set X adjacency vertex_count_2 visited_2 vertex H1 H2 H3 H4 H5
  dsimp only[visited,DFS_adjacency_matrix_2Darray_lib.DFSAdjacencyMatrix2Darray.visited]
  Intros values
  have hv:0≤vertex ∧ vertex<vertex_count_2 := by rw[H1];exact H4
  rw[H1]
  Exists values
  entailer!

private noncomputable def canonical_dfs_adjacency_list_entail_wit_2 : Prop :=
  letI : CEnv := DFS_adjacency_list_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (values : (List Int)) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex)) (PreH5 : ((0 : Int) <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyList.dfs_program (g) (vertex)) X)) (PreH8 : (ZSimpleGraph.visited_values g values visited_set)) ,
  (naive_C_Rules.IntArray.full visited_2 vertex_count_2 ((@replace_Znth Int) (vertex) (1) (values)))
  ** (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows)
|--
  EX split_set : (Int -> Prop), EX split_values : (List Int), EX row_head : Int, EX row : (List Int), EX row_node_addrs : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int)))) ” &&
  “ (row_node_addrs = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int)))) ” &&
  “ (row = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ” &&
  “ (DFSAdjacencyList.visited_extension visited_set split_set) ” &&
  “ (split_set vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (split_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g split_values split_set) ”
  &&  (((adjacency + (vertex * sizeof(PTR)))) # Ptr |-> (row_head))
  ** (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sll row_head row_node_addrs row)
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 split_values)
) ∨
(
forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (vertex : Int) (values : (List Int)) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex)) (PreH5 : ((0 : Int) <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyList.dfs_program (g) (vertex)) X)) (PreH8 : (ZSimpleGraph.visited_values g values visited_set)) ,
  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows)
|--
  EX split_set : (Int -> Prop),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ (DFSAdjacencyList.visited_extension visited_set split_set) ” &&
  “ (split_set vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (split_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g ((@replace_Znth Int) (vertex) (1) (values)) split_set) ”
  &&  (((adjacency + (vertex * sizeof(PTR)))) # Ptr |-> (((@Znth Int) (vertex) (row_ptrs) ((0 : Int)))))
  ** (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sll ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))) ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))) ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))
)

theorem proof_of_dfs_adjacency_list_entail_wit_2 : SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_list_goal.dfs_adjacency_list_entail_wit_2 := by
  change canonical_dfs_adjacency_list_entail_wit_2
  unfold canonical_dfs_adjacency_list_entail_wit_2
  letI : CEnv := DFS_adjacency_list_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  right
  intro g row_ptrs node_addrs rows visited_set X adjacency vertex_count_2 vertex values H1 H2 H3 H4 H5 H6 H7 H8
  let entered:=fun v=>visited_set v ∨ v=vertex
  have hv:=ZSimpleGraph.visited_after g values visited_set vertex H8 H4
  have hs:=safe_enter g vertex visited_set X H7
  have he:visited_extension visited_set entered := fun _ h=>Or.inl h
  have hu:entered vertex := Or.inr rfl
  sep_apply (store_split adjacency g row_ptrs node_addrs rows vertex H4)
  Exists entered
  entailer!

private noncomputable def canonical_dfs_adjacency_list_entail_wit_3 : Prop :=
  letI : CEnv := DFS_adjacency_list_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (split_set : (Int -> Prop)) (split_values : (List Int)) (row_head : Int) (row : (List Int)) (row_node_addrs : (List Int)) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex)) (PreH5 : ((0 : Int) <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))))) (PreH8 : (row_node_addrs = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))))) (PreH9 : (row = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) (PreH10 : (DFSAdjacencyList.visited_extension visited_set split_set)) (PreH11 : (split_set vertex)) (PreH12 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (split_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X)) (PreH13 : (ZSimpleGraph.visited_values g split_values split_set)) ,
  (((adjacency + (vertex * sizeof(PTR)))) # Ptr |-> (row_head))
  ** (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sll row_head row_node_addrs row)
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 split_values)
|--
  EX loop_set : (Int -> Prop), EX loop_values : (List Int), EX row_head_2 : Int, EX row_2 : (List Int), EX row_node_addrs_2 : (List Int), EX done_addrs : (List Int), EX todo_addrs : (List Int), EX done : (List Int), EX todo : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ (row_head_2 = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int)))) ” &&
  “ (row_node_addrs_2 = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int)))) ” &&
  “ (row_2 = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ” &&
  “ (row_node_addrs_2 = (done_addrs ++ todo_addrs)) ” &&
  “ (row_2 = (done ++ todo)) ” &&
  “ (((@Zlength Int) (done_addrs)) = ((@Zlength Int) (done))) ” &&
  “ (DFSAdjacencyList.visited_extension visited_set loop_set) ” &&
  “ (loop_set vertex) ” &&
  “ (DFSAdjacencyList.all_visited done loop_set) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (loop_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g loop_values loop_set) ”
  &&  (((adjacency + (vertex * sizeof(PTR)))) # Ptr |-> (row_head_2))
  ** (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg row_head_2 row_head done_addrs done)
  ** (DFSAdjacencyList.addressed_sll row_head todo_addrs todo)
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 loop_values)
) ∨
(
forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (vertex : Int) (split_set : (Int -> Prop)) (split_values : (List Int)) (row_head : Int) (row : (List Int)) (row_node_addrs : (List Int)) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex)) (PreH5 : ((0 : Int) <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))))) (PreH8 : (row_node_addrs = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))))) (PreH9 : (row = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) (PreH10 : (DFSAdjacencyList.visited_extension visited_set split_set)) (PreH11 : (split_set vertex)) (PreH12 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (split_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X)) (PreH13 : (ZSimpleGraph.visited_values g split_values split_set)) ,
  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sll row_head row_node_addrs row)
|--
  EX loop_set : (Int -> Prop), EX done_addrs : (List Int), EX todo_addrs : (List Int), EX done : (List Int), EX todo : (List Int),
  “ (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int)))) ” &&
  “ (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int)))) ” &&
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ (((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))) = (done_addrs ++ todo_addrs)) ” &&
  “ (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))) = (done ++ todo)) ” &&
  “ (((@Zlength Int) (done_addrs)) = ((@Zlength Int) (done))) ” &&
  “ (DFSAdjacencyList.visited_extension visited_set loop_set) ” &&
  “ (loop_set vertex) ” &&
  “ (DFSAdjacencyList.all_visited done loop_set) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (loop_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g split_values loop_set) ”
  &&  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))) row_head done_addrs done)
  ** (DFSAdjacencyList.addressed_sll row_head todo_addrs todo)
)

theorem proof_of_dfs_adjacency_list_entail_wit_3 : SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_list_goal.dfs_adjacency_list_entail_wit_3 := by
  change canonical_dfs_adjacency_list_entail_wit_3
  unfold canonical_dfs_adjacency_list_entail_wit_3
  letI : CEnv := DFS_adjacency_list_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  right
  intro g row_ptrs node_addrs rows visited_set X adjacency vertex_count_2 vertex split_set split_values row_head row row_node_addrs H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13
  have hv:all_visited [] split_set := by intro v h;cases h
  Exists split_set ([]:List Int) row_node_addrs ([]:List Int) row
  simp only[addressed_sllseg,List.nil_append]
  rw[←H7]
  entailer!

private noncomputable def canonical_dfs_adjacency_list_entail_wit_4 : Prop :=
  letI : CEnv := DFS_adjacency_list_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (loop_set : (Int -> Prop)) (loop_values : (List Int)) (edge_value : Int) (row_head : Int) (row : (List Int)) (row_node_addrs : (List Int)) (done_addrs : (List Int)) (todo_addrs : (List Int)) (done : (List Int)) (todo : (List Int)) ,
forall (PreH1 : (edge_value ≠ (0 : Int))) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : ((0 : Int) < vertex_count_2)) (PreH4 : (vertex_count_2 < INT_MAX)) (PreH5 : (ZSimpleGraph.vertex_valid g vertex)) (PreH6 : ((0 : Int) <= vertex)) (PreH7 : (vertex < vertex_count_2)) (PreH8 : (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))))) (PreH9 : (row_node_addrs = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))))) (PreH10 : (row = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) (PreH11 : (row_node_addrs = (done_addrs ++ todo_addrs))) (PreH12 : (row = (done ++ todo))) (PreH13 : (((@Zlength Int) (done_addrs)) = ((@Zlength Int) (done)))) (PreH14 : (DFSAdjacencyList.visited_extension visited_set loop_set)) (PreH15 : (loop_set vertex)) (PreH16 : (DFSAdjacencyList.all_visited done loop_set)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (loop_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X)) (PreH18 : (ZSimpleGraph.visited_values g loop_values loop_set)) ,
  (((adjacency + (vertex * sizeof(PTR)))) # Ptr |-> (row_head))
  ** (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg row_head edge_value done_addrs done)
  ** (DFSAdjacencyList.addressed_sll edge_value todo_addrs todo)
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 loop_values)
|--
  EX cursor_set : (Int -> Prop), EX cursor_values : (List Int), EX row_head_2 : Int, EX next : Int, EX datum : Int, EX row_2 : (List Int), EX row_node_addrs_2 : (List Int), EX done_addrs_2 : (List Int), EX rest_addrs : (List Int), EX done_2 : (List Int), EX rest : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (ZSimpleGraph.vertex_valid g datum) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= datum) ” &&
  “ (datum < vertex_count_2) ” &&
  “ (edge_value ≠ (0 : Int)) ” &&
  “ (row_head_2 = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int)))) ” &&
  “ (row_node_addrs_2 = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int)))) ” &&
  “ (row_2 = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ” &&
  “ (row_node_addrs_2 = (done_addrs_2 ++ (edge_value :: rest_addrs))) ” &&
  “ (row_2 = (done_2 ++ (datum :: rest))) ” &&
  “ (((@Zlength Int) (done_addrs_2)) = ((@Zlength Int) (done_2))) ” &&
  “ (DFSAdjacencyList.visited_extension visited_set cursor_set) ” &&
  “ (cursor_set vertex) ” &&
  “ (DFSAdjacencyList.all_visited done_2 cursor_set) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (cursor_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g cursor_values cursor_set) ”
  &&  (((adjacency + (vertex * sizeof(PTR)))) # Ptr |-> (row_head_2))
  ** (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg row_head_2 edge_value done_addrs_2 done_2)
  ** ((&((edge_value # "list")  ->ₛ "data")) # Int |-> (datum))
  ** ((&((edge_value # "list")  ->ₛ "next")) # Ptr |-> (next))
  ** (DFSAdjacencyList.addressed_sll next rest_addrs rest)
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 cursor_values)
) ∨
(
forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (vertex : Int) (loop_set : (Int -> Prop)) (loop_values : (List Int)) (edge_value : Int) (row_head : Int) (row : (List Int)) (row_node_addrs : (List Int)) (done_addrs : (List Int)) (todo_addrs : (List Int)) (done : (List Int)) (todo : (List Int)) ,
forall (PreH1 : (edge_value ≠ (0 : Int))) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : ((0 : Int) < vertex_count_2)) (PreH4 : (vertex_count_2 < INT_MAX)) (PreH5 : (ZSimpleGraph.vertex_valid g vertex)) (PreH6 : ((0 : Int) <= vertex)) (PreH7 : (vertex < vertex_count_2)) (PreH8 : (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))))) (PreH9 : (row_node_addrs = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))))) (PreH10 : (row = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) (PreH11 : (row_node_addrs = (done_addrs ++ todo_addrs))) (PreH12 : (row = (done ++ todo))) (PreH13 : (((@Zlength Int) (done_addrs)) = ((@Zlength Int) (done)))) (PreH14 : (DFSAdjacencyList.visited_extension visited_set loop_set)) (PreH15 : (loop_set vertex)) (PreH16 : (DFSAdjacencyList.all_visited done loop_set)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (loop_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X)) (PreH18 : (ZSimpleGraph.visited_values g loop_values loop_set)) ,
  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg row_head edge_value done_addrs done)
  ** (DFSAdjacencyList.addressed_sll edge_value todo_addrs todo)
|--
  EX cursor_set : (Int -> Prop), EX next : Int, EX datum : Int, EX done_addrs_2 : (List Int), EX rest_addrs : (List Int), EX done_2 : (List Int), EX rest : (List Int),
  “ (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int)))) ” &&
  “ (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int)))) ” &&
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (ZSimpleGraph.vertex_valid g datum) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= datum) ” &&
  “ (datum < vertex_count_2) ” &&
  “ (edge_value ≠ (0 : Int)) ” &&
  “ (((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))) = (done_addrs_2 ++ (edge_value :: rest_addrs))) ” &&
  “ (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))) = (done_2 ++ (datum :: rest))) ” &&
  “ (((@Zlength Int) (done_addrs_2)) = ((@Zlength Int) (done_2))) ” &&
  “ (DFSAdjacencyList.visited_extension visited_set cursor_set) ” &&
  “ (cursor_set vertex) ” &&
  “ (DFSAdjacencyList.all_visited done_2 cursor_set) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (cursor_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g loop_values cursor_set) ”
  &&  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))) edge_value done_addrs_2 done_2)
  ** ((&((edge_value # "list")  ->ₛ "data")) # Int |-> (datum))
  ** ((&((edge_value # "list")  ->ₛ "next")) # Ptr |-> (next))
  ** (DFSAdjacencyList.addressed_sll next rest_addrs rest)
)

theorem proof_of_dfs_adjacency_list_entail_wit_4 : SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_list_goal.dfs_adjacency_list_entail_wit_4 := by
  change canonical_dfs_adjacency_list_entail_wit_4
  unfold canonical_dfs_adjacency_list_entail_wit_4
  letI : CEnv := DFS_adjacency_list_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  right
  intro g row_ptrs node_addrs rows visited_set X adjacency vertex_count_2 vertex loop_set loop_values edge_value row_head row row_node_addrs done_addrs todo_addrs done todo H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  prop_apply (graph_except_model adjacency g row_ptrs node_addrs rows vertex)
  pureIntros
  have hm:adjacency_lists_model g rows := by assumption
  cases todo_addrs with
  | nil =>
    cases todo <;> simp only[addressed_sll,addressed_sllseg] <;> entailer!
  | cons node rest_addrs =>
    cases todo with
    | nil => simp only[addressed_sll,addressed_sllseg];entailer!
    | cons datum rest =>
      simp only[addressed_sll,addressed_sllseg]
      Intros next
      have hecursor:edge_value=node := by tauto
      subst node
      have he:=row_neighbor g rows vertex datum done rest hm H5 (H10.symm.trans H12)
      have hv:=he.2.1
      have hd0:0≤datum := hv.1
      have hd1:datum<vertex_count_2 := by have :=hv.2;omega
      Exists loop_set next datum done_addrs rest_addrs done rest
      rw[←H8]
      entailer!

private noncomputable def canonical_dfs_adjacency_list_entail_wit_5 : Prop :=
  letI : CEnv := DFS_adjacency_list_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (cursor_set : (Int -> Prop)) (cursor_values : (List Int)) (edge_value : Int) (row_head : Int) (next : Int) (datum : Int) (row : (List Int)) (row_node_addrs : (List Int)) (done_addrs : (List Int)) (rest_addrs : (List Int)) (done : (List Int)) (rest : (List Int)) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex)) (PreH5 : (ZSimpleGraph.vertex_valid g datum)) (PreH6 : ((0 : Int) <= vertex)) (PreH7 : (vertex < vertex_count_2)) (PreH8 : ((0 : Int) <= datum)) (PreH9 : (datum < vertex_count_2)) (PreH10 : (edge_value ≠ (0 : Int))) (PreH11 : (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))))) (PreH12 : (row_node_addrs = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))))) (PreH13 : (row = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) (PreH14 : (row_node_addrs = (done_addrs ++ (edge_value :: rest_addrs)))) (PreH15 : (row = (done ++ (datum :: rest)))) (PreH16 : (((@Zlength Int) (done_addrs)) = ((@Zlength Int) (done)))) (PreH17 : (DFSAdjacencyList.visited_extension visited_set cursor_set)) (PreH18 : (cursor_set vertex)) (PreH19 : (DFSAdjacencyList.all_visited done cursor_set)) (PreH20 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (cursor_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X)) (PreH21 : (ZSimpleGraph.visited_values g cursor_values cursor_set)) ,
  (((adjacency + (vertex * sizeof(PTR)))) # Ptr |-> (row_head))
  ** (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg row_head edge_value done_addrs done)
  ** ((&((edge_value # "list")  ->ₛ "data")) # Int |-> (datum))
  ** ((&((edge_value # "list")  ->ₛ "next")) # Ptr |-> (next))
  ** (DFSAdjacencyList.addressed_sll next rest_addrs rest)
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 cursor_values)
|--
  EX read_set : (Int -> Prop), EX read_values : (List Int), EX row_head_2 : Int, EX next_2 : Int, EX row_2 : (List Int), EX row_node_addrs_2 : (List Int), EX done_addrs_2 : (List Int), EX rest_addrs_2 : (List Int), EX done_2 : (List Int), EX rest_2 : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (ZSimpleGraph.vertex_valid g datum) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= datum) ” &&
  “ (datum < vertex_count_2) ” &&
  “ (edge_value ≠ (0 : Int)) ” &&
  “ (row_head_2 = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int)))) ” &&
  “ (row_node_addrs_2 = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int)))) ” &&
  “ (row_2 = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ” &&
  “ (row_node_addrs_2 = (done_addrs_2 ++ (edge_value :: rest_addrs_2))) ” &&
  “ (row_2 = (done_2 ++ (datum :: rest_2))) ” &&
  “ (((@Zlength Int) (done_addrs_2)) = ((@Zlength Int) (done_2))) ” &&
  “ (DFSAdjacencyList.visited_extension visited_set read_set) ” &&
  “ (read_set vertex) ” &&
  “ (DFSAdjacencyList.all_visited done_2 read_set) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (read_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g read_values read_set) ”
  &&  (((adjacency + (vertex * sizeof(PTR)))) # Ptr |-> (row_head_2))
  ** (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg row_head_2 edge_value done_addrs_2 done_2)
  ** ((&((edge_value # "list")  ->ₛ "data")) # Int |-> (datum))
  ** ((&((edge_value # "list")  ->ₛ "next")) # Ptr |-> (next_2))
  ** (DFSAdjacencyList.addressed_sll next_2 rest_addrs_2 rest_2)
  ** (((visited_2 + (datum * sizeof(INT)))) # Int |-> (((@Znth Int) (datum) (read_values) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i visited_2 datum (0 : Int) vertex_count_2 read_values)
) ∨
(
forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (cursor_set : (Int -> Prop)) (cursor_values : (List Int)) (edge_value : Int) (row_head : Int) (next : Int) (datum : Int) (row : (List Int)) (row_node_addrs : (List Int)) (done_addrs : (List Int)) (rest_addrs : (List Int)) (done : (List Int)) (rest : (List Int)) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex)) (PreH5 : (ZSimpleGraph.vertex_valid g datum)) (PreH6 : ((0 : Int) <= vertex)) (PreH7 : (vertex < vertex_count_2)) (PreH8 : ((0 : Int) <= datum)) (PreH9 : (datum < vertex_count_2)) (PreH10 : (edge_value ≠ (0 : Int))) (PreH11 : (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))))) (PreH12 : (row_node_addrs = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))))) (PreH13 : (row = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) (PreH14 : (row_node_addrs = (done_addrs ++ (edge_value :: rest_addrs)))) (PreH15 : (row = (done ++ (datum :: rest)))) (PreH16 : (((@Zlength Int) (done_addrs)) = ((@Zlength Int) (done)))) (PreH17 : (DFSAdjacencyList.visited_extension visited_set cursor_set)) (PreH18 : (cursor_set vertex)) (PreH19 : (DFSAdjacencyList.all_visited done cursor_set)) (PreH20 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (cursor_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X)) (PreH21 : (ZSimpleGraph.visited_values g cursor_values cursor_set)) ,
  (naive_C_Rules.IntArray.missing_i visited_2 datum (0 : Int) vertex_count_2 cursor_values)
  ** (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg row_head edge_value done_addrs done)
  ** (DFSAdjacencyList.addressed_sll next rest_addrs rest)
|--
  EX read_set : (Int -> Prop), EX read_values : (List Int), EX done_addrs_2 : (List Int), EX rest_addrs_2 : (List Int), EX done_2 : (List Int), EX rest_2 : (List Int),
  “ (((@Znth Int) (datum) (read_values) ((0 : Int))) = (Znth datum cursor_values (0 : Int))) ” &&
  “ (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int)))) ” &&
  “ (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int)))) ” &&
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (ZSimpleGraph.vertex_valid g datum) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= datum) ” &&
  “ (datum < vertex_count_2) ” &&
  “ (edge_value ≠ (0 : Int)) ” &&
  “ (((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))) = (done_addrs_2 ++ (edge_value :: rest_addrs_2))) ” &&
  “ (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))) = (done_2 ++ (datum :: rest_2))) ” &&
  “ (((@Zlength Int) (done_addrs_2)) = ((@Zlength Int) (done_2))) ” &&
  “ (DFSAdjacencyList.visited_extension visited_set read_set) ” &&
  “ (read_set vertex) ” &&
  “ (DFSAdjacencyList.all_visited done_2 read_set) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (read_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g read_values read_set) ”
  &&  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))) edge_value done_addrs_2 done_2)
  ** (DFSAdjacencyList.addressed_sll next rest_addrs_2 rest_2)
  ** (naive_C_Rules.IntArray.missing_i visited_2 datum (0 : Int) vertex_count_2 read_values)
)

theorem proof_of_dfs_adjacency_list_entail_wit_5 : SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_list_goal.dfs_adjacency_list_entail_wit_5 := by
  change canonical_dfs_adjacency_list_entail_wit_5
  unfold canonical_dfs_adjacency_list_entail_wit_5
  letI : CEnv := DFS_adjacency_list_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  right
  intro g row_ptrs node_addrs rows visited_set X adjacency vertex_count_2 visited_2 vertex cursor_set cursor_values edge_value row_head next datum row row_node_addrs done_addrs rest_addrs done rest H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  Exists cursor_set cursor_values done_addrs rest_addrs done rest
  rw[←H11]
  entailer!

private noncomputable def canonical_dfs_adjacency_list_entail_wit_6 : Prop :=
  letI : CEnv := DFS_adjacency_list_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (read_set : (Int -> Prop)) (read_values : (List Int)) (edge_value : Int) (row_head : Int) (next : Int) (row : (List Int)) (row_node_addrs : (List Int)) (done_addrs : (List Int)) (rest_addrs : (List Int)) (done : (List Int)) (rest : (List Int)) (neighbor : Int) ,
forall (PreH1 : (((@Znth Int) (neighbor) (read_values) ((0 : Int))) = (0 : Int))) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : ((0 : Int) < vertex_count_2)) (PreH4 : (vertex_count_2 < INT_MAX)) (PreH5 : (ZSimpleGraph.vertex_valid g vertex)) (PreH6 : (ZSimpleGraph.vertex_valid g neighbor)) (PreH7 : ((0 : Int) <= vertex)) (PreH8 : (vertex < vertex_count_2)) (PreH9 : ((0 : Int) <= neighbor)) (PreH10 : (neighbor < vertex_count_2)) (PreH11 : (edge_value ≠ (0 : Int))) (PreH12 : (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))))) (PreH13 : (row_node_addrs = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))))) (PreH14 : (row = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) (PreH15 : (row_node_addrs = (done_addrs ++ (edge_value :: rest_addrs)))) (PreH16 : (row = (done ++ (neighbor :: rest)))) (PreH17 : (((@Zlength Int) (done_addrs)) = ((@Zlength Int) (done)))) (PreH18 : (DFSAdjacencyList.visited_extension visited_set read_set)) (PreH19 : (read_set vertex)) (PreH20 : (DFSAdjacencyList.all_visited done read_set)) (PreH21 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (read_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X)) (PreH22 : (ZSimpleGraph.visited_values g read_values read_set)) ,
  (((adjacency + (vertex * sizeof(PTR)))) # Ptr |-> (row_head))
  ** (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg row_head edge_value done_addrs done)
  ** ((&((edge_value # "list")  ->ₛ "data")) # Int |-> (neighbor))
  ** ((&((edge_value # "list")  ->ₛ "next")) # Ptr |-> (next))
  ** (DFSAdjacencyList.addressed_sll next rest_addrs rest)
  ** (((visited_2 + (neighbor * sizeof(INT)))) # Int |-> (((@Znth Int) (neighbor) (read_values) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i visited_2 neighbor (0 : Int) vertex_count_2 read_values)
|--
  EX call_set : (Int -> Prop), EX row_head_2 : Int, EX row_2 : (List Int), EX row_node_addrs_2 : (List Int), EX done_addrs_2 : (List Int), EX rest_addrs_2 : (List Int), EX done_2 : (List Int), EX rest_2 : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (ZSimpleGraph.vertex_valid g neighbor) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (edge_value ≠ (0 : Int)) ” &&
  “ (row_head_2 = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int)))) ” &&
  “ (row_node_addrs_2 = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int)))) ” &&
  “ (row_2 = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ” &&
  “ (row_node_addrs_2 = (done_addrs_2 ++ (edge_value :: rest_addrs_2))) ” &&
  “ (row_2 = (done_2 ++ (neighbor :: rest_2))) ” &&
  “ (((@Zlength Int) (done_addrs_2)) = ((@Zlength Int) (done_2))) ” &&
  “ (DFSAdjacencyList.visited_extension visited_set call_set) ” &&
  “ (call_set vertex) ” &&
  “ (DFSAdjacencyList.all_visited done_2 call_set) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (call_set)) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit Unit) ((DFSAdjacencyList.dfs_program (g) (neighbor))) ((DFSAdjacencyList.dfs_continue (g) (vertex)))) X) ”
  &&  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows)
  ** (DFSAdjacencyList.visited visited_2 g call_set)
) ∨
(
forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (read_set : (Int -> Prop)) (read_values : (List Int)) (edge_value : Int) (row_head : Int) (next : Int) (row : (List Int)) (row_node_addrs : (List Int)) (done_addrs : (List Int)) (rest_addrs : (List Int)) (done : (List Int)) (rest : (List Int)) (neighbor : Int) ,
forall (PreH1 : (((@Znth Int) (neighbor) (read_values) ((0 : Int))) <= INT_MAX)) (PreH2 : (neighbor <= INT_MAX)) (PreH3 : (((@Znth Int) (neighbor) (read_values) ((0 : Int))) >= INT_MIN)) (PreH4 : (neighbor >= INT_MIN)) (PreH5 : (((@Znth Int) (neighbor) (read_values) ((0 : Int))) = (0 : Int))) (PreH6 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH7 : ((0 : Int) < vertex_count_2)) (PreH8 : (vertex_count_2 < INT_MAX)) (PreH9 : (ZSimpleGraph.vertex_valid g vertex)) (PreH10 : (ZSimpleGraph.vertex_valid g neighbor)) (PreH11 : ((0 : Int) <= vertex)) (PreH12 : (vertex < vertex_count_2)) (PreH13 : ((0 : Int) <= neighbor)) (PreH14 : (neighbor < vertex_count_2)) (PreH15 : (edge_value ≠ (0 : Int))) (PreH16 : (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))))) (PreH17 : (row_node_addrs = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))))) (PreH18 : (row = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) (PreH19 : (row_node_addrs = (done_addrs ++ (edge_value :: rest_addrs)))) (PreH20 : (row = (done ++ (neighbor :: rest)))) (PreH21 : (((@Zlength Int) (done_addrs)) = ((@Zlength Int) (done)))) (PreH22 : (DFSAdjacencyList.visited_extension visited_set read_set)) (PreH23 : (read_set vertex)) (PreH24 : (DFSAdjacencyList.all_visited done read_set)) (PreH25 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (read_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X)) (PreH26 : (ZSimpleGraph.visited_values g read_values read_set)) ,
  (((adjacency + (vertex * sizeof(PTR)))) # Ptr |-> (row_head))
  ** (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg row_head edge_value done_addrs done)
  ** ((&((edge_value # "list")  ->ₛ "data")) # Int |-> (neighbor))
  ** ((&((edge_value # "list")  ->ₛ "next")) # Ptr |-> (next))
  ** (DFSAdjacencyList.addressed_sll next rest_addrs rest)
  ** (((visited_2 + (neighbor * sizeof(INT)))) # Int |-> (((@Znth Int) (neighbor) (read_values) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i visited_2 neighbor (0 : Int) vertex_count_2 read_values)
|--
  EX call_set : (Int -> Prop), EX done_addrs_2 : (List Int), EX rest_addrs_2 : (List Int), EX done_2 : (List Int), EX rest_2 : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (ZSimpleGraph.vertex_valid g neighbor) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (edge_value ≠ (0 : Int)) ” &&
  “ (((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))) = (done_addrs_2 ++ (edge_value :: rest_addrs_2))) ” &&
  “ (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))) = (done_2 ++ (neighbor :: rest_2))) ” &&
  “ (((@Zlength Int) (done_addrs_2)) = ((@Zlength Int) (done_2))) ” &&
  “ (DFSAdjacencyList.visited_extension visited_set call_set) ” &&
  “ (call_set vertex) ” &&
  “ (DFSAdjacencyList.all_visited done_2 call_set) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (call_set)) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit Unit) ((DFSAdjacencyList.dfs_program (g) (neighbor))) ((DFSAdjacencyList.dfs_continue (g) (vertex)))) X) ”
  &&  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows)
  ** (DFSAdjacencyList.visited visited_2 g call_set)
)

theorem proof_of_dfs_adjacency_list_entail_wit_6 : SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_list_goal.dfs_adjacency_list_entail_wit_6 := by
  change canonical_dfs_adjacency_list_entail_wit_6
  unfold canonical_dfs_adjacency_list_entail_wit_6
  letI : CEnv := DFS_adjacency_list_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  right
  intro g row_ptrs node_addrs rows visited_set X adjacency vertex_count_2 visited_2 vertex read_set read_values edge_value row_head next row row_node_addrs done_addrs rest_addrs done rest neighbor H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26
  prop_apply (graph_except_model adjacency g row_ptrs node_addrs rows vertex)
  pureIntros
  have hm:adjacency_lists_model g rows := by assumption
  have he:=row_neighbor g rows vertex neighbor done rest hm H9 (H18.symm.trans H20)
  have hn:¬read_set neighbor := by intro h;exact (visited_bit g read_values read_set neighbor H26 H10).mpr h H5
  have hs:=safe_call g vertex neighbor read_set X H25 he hn
  have ha:=naive_C_Rules.IntArray.missing_i_merge_to_full visited_2 neighbor vertex_count_2 (Znth neighbor read_values 0) read_values ⟨H13,H14⟩
  rw[replace_Znth_Znth] at ha
  sep_apply ha
  sep_apply (node_sll edge_value next neighbor rest_addrs rest H15)
  sep_apply (seg_sll row_head edge_value done_addrs (edge_value::rest_addrs) done (neighbor::rest))
  have hg:=store_merge adjacency g row_ptrs node_addrs rows vertex H9
  rw[←H16,←H17,←H18,H19,H20] at hg
  sep_apply hg
  Exists read_set done_addrs rest_addrs done rest
  dsimp only[visited,DFS_adjacency_matrix_2Darray_lib.DFSAdjacencyMatrix2Darray.visited]
  Exists read_values
  rw[←H6]
  entailer!

private noncomputable def canonical_dfs_adjacency_list_entail_wit_7 : Prop :=
  letI : CEnv := DFS_adjacency_list_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (visited_set_2 : (Int -> Prop)) (edge_value : Int) (row_head : Int) (row : (List Int)) (row_node_addrs : (List Int)) (done_addrs : (List Int)) (rest_addrs : (List Int)) (done : (List Int)) (rest : (List Int)) (neighbor : Int) (bind_visited_set : (Int -> Prop)) ,
forall (PreH1 : (DFSAdjacencyList.visited_extension visited_set_2 bind_visited_set)) (PreH2 : (bind_visited_set neighbor)) (PreH3 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (bind_visited_set)) ((@applyf Unit ( MonadLib.StateRelMonad.M  (Int -> Prop) Unit)) ((DFSAdjacencyList.dfs_continue (g) (vertex))) ( Unit.unit )) X)) (PreH4 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH5 : ((0 : Int) < vertex_count_2)) (PreH6 : (vertex_count_2 < INT_MAX)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex)) (PreH8 : (ZSimpleGraph.vertex_valid g neighbor)) (PreH9 : ((0 : Int) <= vertex)) (PreH10 : (vertex < vertex_count_2)) (PreH11 : ((0 : Int) <= neighbor)) (PreH12 : (neighbor < vertex_count_2)) (PreH13 : (edge_value ≠ (0 : Int))) (PreH14 : (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))))) (PreH15 : (row_node_addrs = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))))) (PreH16 : (row = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) (PreH17 : (row_node_addrs = (done_addrs ++ (edge_value :: rest_addrs)))) (PreH18 : (row = (done ++ (neighbor :: rest)))) (PreH19 : (((@Zlength Int) (done_addrs)) = ((@Zlength Int) (done)))) (PreH20 : (DFSAdjacencyList.visited_extension visited_set visited_set_2)) (PreH21 : (visited_set_2 vertex)) (PreH22 : (DFSAdjacencyList.all_visited done visited_set_2)) ,
  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows)
  ** (DFSAdjacencyList.visited visited_2 g bind_visited_set)
|--
  EX after_set : (Int -> Prop), EX after_values : (List Int), EX row_head_2 : Int, EX next : Int, EX row_2 : (List Int), EX row_node_addrs_2 : (List Int), EX done_addrs_2 : (List Int), EX rest_addrs_2 : (List Int), EX done_2 : (List Int), EX rest_2 : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (ZSimpleGraph.vertex_valid g neighbor) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (edge_value ≠ (0 : Int)) ” &&
  “ (row_head_2 = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int)))) ” &&
  “ (row_node_addrs_2 = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int)))) ” &&
  “ (row_2 = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ” &&
  “ (row_node_addrs_2 = (done_addrs_2 ++ (edge_value :: rest_addrs_2))) ” &&
  “ (row_2 = (done_2 ++ (neighbor :: rest_2))) ” &&
  “ (((@Zlength Int) (done_addrs_2)) = ((@Zlength Int) (done_2))) ” &&
  “ (DFSAdjacencyList.visited_extension visited_set after_set) ” &&
  “ (after_set vertex) ” &&
  “ (DFSAdjacencyList.all_visited (done_2 ++ (neighbor :: (@List.nil Int))) after_set) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (after_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g after_values after_set) ”
  &&  (((adjacency + (vertex * sizeof(PTR)))) # Ptr |-> (row_head_2))
  ** (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg row_head_2 edge_value done_addrs_2 done_2)
  ** ((&((edge_value # "list")  ->ₛ "data")) # Int |-> (neighbor))
  ** ((&((edge_value # "list")  ->ₛ "next")) # Ptr |-> (next))
  ** (DFSAdjacencyList.addressed_sll next rest_addrs_2 rest_2)
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 after_values)
) ∨
(
forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (visited_set_2 : (Int -> Prop)) (edge_value : Int) (row_head : Int) (row : (List Int)) (row_node_addrs : (List Int)) (done_addrs : (List Int)) (rest_addrs : (List Int)) (done : (List Int)) (rest : (List Int)) (neighbor : Int) (bind_visited_set : (Int -> Prop)) ,
forall (PreH1 : (DFSAdjacencyList.visited_extension visited_set_2 bind_visited_set)) (PreH2 : (bind_visited_set neighbor)) (PreH3 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (bind_visited_set)) ((@applyf Unit ( MonadLib.StateRelMonad.M  (Int -> Prop) Unit)) ((DFSAdjacencyList.dfs_continue (g) (vertex))) ( Unit.unit )) X)) (PreH4 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH5 : ((0 : Int) < vertex_count_2)) (PreH6 : (vertex_count_2 < INT_MAX)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex)) (PreH8 : (ZSimpleGraph.vertex_valid g neighbor)) (PreH9 : ((0 : Int) <= vertex)) (PreH10 : (vertex < vertex_count_2)) (PreH11 : ((0 : Int) <= neighbor)) (PreH12 : (neighbor < vertex_count_2)) (PreH13 : (edge_value ≠ (0 : Int))) (PreH14 : (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))))) (PreH15 : (row_node_addrs = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))))) (PreH16 : (row = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) (PreH17 : (row_node_addrs = (done_addrs ++ (edge_value :: rest_addrs)))) (PreH18 : (row = (done ++ (neighbor :: rest)))) (PreH19 : (((@Zlength Int) (done_addrs)) = ((@Zlength Int) (done)))) (PreH20 : (DFSAdjacencyList.visited_extension visited_set visited_set_2)) (PreH21 : (visited_set_2 vertex)) (PreH22 : (DFSAdjacencyList.all_visited done visited_set_2)) ,
  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows)
  ** (DFSAdjacencyList.visited visited_2 g bind_visited_set)
|--
  EX after_set : (Int -> Prop), EX after_values : (List Int), EX next : Int, EX done_addrs_2 : (List Int), EX rest_addrs_2 : (List Int), EX done_2 : (List Int), EX rest_2 : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (ZSimpleGraph.vertex_valid g neighbor) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (edge_value ≠ (0 : Int)) ” &&
  “ (((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))) = (done_addrs_2 ++ (edge_value :: rest_addrs_2))) ” &&
  “ (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))) = (done_2 ++ (neighbor :: rest_2))) ” &&
  “ (((@Zlength Int) (done_addrs_2)) = ((@Zlength Int) (done_2))) ” &&
  “ (DFSAdjacencyList.visited_extension visited_set after_set) ” &&
  “ (after_set vertex) ” &&
  “ (DFSAdjacencyList.all_visited (done_2 ++ (neighbor :: (@List.nil Int))) after_set) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (after_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g after_values after_set) ”
  &&  (((adjacency + (vertex * sizeof(PTR)))) # Ptr |-> (((@Znth Int) (vertex) (row_ptrs) ((0 : Int)))))
  ** (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))) edge_value done_addrs_2 done_2)
  ** ((&((edge_value # "list")  ->ₛ "data")) # Int |-> (neighbor))
  ** ((&((edge_value # "list")  ->ₛ "next")) # Ptr |-> (next))
  ** (DFSAdjacencyList.addressed_sll next rest_addrs_2 rest_2)
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 after_values)
)

theorem proof_of_dfs_adjacency_list_entail_wit_7 : SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_list_goal.dfs_adjacency_list_entail_wit_7 := by
  change canonical_dfs_adjacency_list_entail_wit_7
  unfold canonical_dfs_adjacency_list_entail_wit_7
  letI : CEnv := DFS_adjacency_list_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  right
  intro g row_ptrs node_addrs rows visited_set X adjacency vertex_count_2 visited_2 vertex visited_set_2 edge_value row_head row row_node_addrs done_addrs rest_addrs done rest neighbor bind_visited_set H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22
  have he:visited_extension visited_set bind_visited_set := fun v h=>H1 v (H20 v h)
  have hu:bind_visited_set vertex := H1 vertex H21
  have hv:=visited_snoc done neighbor visited_set_2 bind_visited_set H22 H1 H2
  have hs:safeExec (Eq bind_visited_set) (dfs_loop g vertex) X := H3
  dsimp only[visited,DFS_adjacency_matrix_2Darray_lib.DFSAdjacencyMatrix2Darray.visited]
  Intros values
  sep_apply (store_split adjacency g row_ptrs node_addrs rows vertex H7)
  have hr:=reverse_split (Znth vertex row_ptrs 0) edge_value done_addrs rest_addrs done rest neighbor H19
  rw[←H17,H15,←H18,H16] at hr
  sep_apply hr
  Intros next
  Exists bind_visited_set values next done_addrs rest_addrs done rest
  rw[H4]
  entailer!

private noncomputable def canonical_dfs_adjacency_list_entail_wit_8_1 : Prop :=
  letI : CEnv := DFS_adjacency_list_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (after_set : (Int -> Prop)) (after_values : (List Int)) (edge_value : Int) (row_head : Int) (next : Int) (row : (List Int)) (row_node_addrs : (List Int)) (done_addrs : (List Int)) (rest_addrs : (List Int)) (done : (List Int)) (rest : (List Int)) (neighbor : Int) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex)) (PreH5 : (ZSimpleGraph.vertex_valid g neighbor)) (PreH6 : ((0 : Int) <= vertex)) (PreH7 : (vertex < vertex_count_2)) (PreH8 : ((0 : Int) <= neighbor)) (PreH9 : (neighbor < vertex_count_2)) (PreH10 : (edge_value ≠ (0 : Int))) (PreH11 : (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))))) (PreH12 : (row_node_addrs = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))))) (PreH13 : (row = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) (PreH14 : (row_node_addrs = (done_addrs ++ (edge_value :: rest_addrs)))) (PreH15 : (row = (done ++ (neighbor :: rest)))) (PreH16 : (((@Zlength Int) (done_addrs)) = ((@Zlength Int) (done)))) (PreH17 : (DFSAdjacencyList.visited_extension visited_set after_set)) (PreH18 : (after_set vertex)) (PreH19 : (DFSAdjacencyList.all_visited (done ++ (neighbor :: (@List.nil Int))) after_set)) (PreH20 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (after_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X)) (PreH21 : (ZSimpleGraph.visited_values g after_values after_set)) ,
  (((adjacency + (vertex * sizeof(PTR)))) # Ptr |-> (row_head))
  ** (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg row_head edge_value done_addrs done)
  ** ((&((edge_value # "list")  ->ₛ "data")) # Int |-> (neighbor))
  ** ((&((edge_value # "list")  ->ₛ "next")) # Ptr |-> (next))
  ** (DFSAdjacencyList.addressed_sll next rest_addrs rest)
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 after_values)
|--
  EX next_set : (Int -> Prop), EX next_values : (List Int), EX row_head_2 : Int, EX next_2 : Int, EX row_2 : (List Int), EX row_node_addrs_2 : (List Int), EX done_addrs_2 : (List Int), EX rest_addrs_2 : (List Int), EX done_2 : (List Int), EX rest_2 : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (ZSimpleGraph.vertex_valid g neighbor) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (edge_value ≠ (0 : Int)) ” &&
  “ (row_head_2 = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int)))) ” &&
  “ (row_node_addrs_2 = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int)))) ” &&
  “ (row_2 = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ” &&
  “ (row_node_addrs_2 = (done_addrs_2 ++ (edge_value :: rest_addrs_2))) ” &&
  “ (row_2 = (done_2 ++ (neighbor :: rest_2))) ” &&
  “ (((@Zlength Int) (done_addrs_2)) = ((@Zlength Int) (done_2))) ” &&
  “ (DFSAdjacencyList.visited_extension visited_set next_set) ” &&
  “ (next_set vertex) ” &&
  “ (DFSAdjacencyList.all_visited (done_2 ++ (neighbor :: (@List.nil Int))) next_set) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (next_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g next_values next_set) ”
  &&  (((adjacency + (vertex * sizeof(PTR)))) # Ptr |-> (row_head_2))
  ** (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg row_head_2 edge_value done_addrs_2 done_2)
  ** ((&((edge_value # "list")  ->ₛ "data")) # Int |-> (neighbor))
  ** ((&((edge_value # "list")  ->ₛ "next")) # Ptr |-> (next_2))
  ** (DFSAdjacencyList.addressed_sll next_2 rest_addrs_2 rest_2)
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 next_values)
) ∨
(
forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (vertex : Int) (after_set : (Int -> Prop)) (after_values : (List Int)) (edge_value : Int) (row_head : Int) (next : Int) (row : (List Int)) (row_node_addrs : (List Int)) (done_addrs : (List Int)) (rest_addrs : (List Int)) (done : (List Int)) (rest : (List Int)) (neighbor : Int) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex)) (PreH5 : (ZSimpleGraph.vertex_valid g neighbor)) (PreH6 : ((0 : Int) <= vertex)) (PreH7 : (vertex < vertex_count_2)) (PreH8 : ((0 : Int) <= neighbor)) (PreH9 : (neighbor < vertex_count_2)) (PreH10 : (edge_value ≠ (0 : Int))) (PreH11 : (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))))) (PreH12 : (row_node_addrs = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))))) (PreH13 : (row = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) (PreH14 : (row_node_addrs = (done_addrs ++ (edge_value :: rest_addrs)))) (PreH15 : (row = (done ++ (neighbor :: rest)))) (PreH16 : (((@Zlength Int) (done_addrs)) = ((@Zlength Int) (done)))) (PreH17 : (DFSAdjacencyList.visited_extension visited_set after_set)) (PreH18 : (after_set vertex)) (PreH19 : (DFSAdjacencyList.all_visited (done ++ (neighbor :: (@List.nil Int))) after_set)) (PreH20 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (after_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X)) (PreH21 : (ZSimpleGraph.visited_values g after_values after_set)) ,
  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg row_head edge_value done_addrs done)
  ** (DFSAdjacencyList.addressed_sll next rest_addrs rest)
|--
  EX next_set : (Int -> Prop), EX done_addrs_2 : (List Int), EX rest_addrs_2 : (List Int), EX done_2 : (List Int), EX rest_2 : (List Int),
  “ (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int)))) ” &&
  “ (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int)))) ” &&
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (ZSimpleGraph.vertex_valid g neighbor) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (edge_value ≠ (0 : Int)) ” &&
  “ (((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))) = (done_addrs_2 ++ (edge_value :: rest_addrs_2))) ” &&
  “ (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))) = (done_2 ++ (neighbor :: rest_2))) ” &&
  “ (((@Zlength Int) (done_addrs_2)) = ((@Zlength Int) (done_2))) ” &&
  “ (DFSAdjacencyList.visited_extension visited_set next_set) ” &&
  “ (next_set vertex) ” &&
  “ (DFSAdjacencyList.all_visited (done_2 ++ (neighbor :: (@List.nil Int))) next_set) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (next_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g after_values next_set) ”
  &&  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))) edge_value done_addrs_2 done_2)
  ** (DFSAdjacencyList.addressed_sll next rest_addrs_2 rest_2)
)

theorem proof_of_dfs_adjacency_list_entail_wit_8_1 : SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_list_goal.dfs_adjacency_list_entail_wit_8_1 := by
  change canonical_dfs_adjacency_list_entail_wit_8_1
  unfold canonical_dfs_adjacency_list_entail_wit_8_1
  letI : CEnv := DFS_adjacency_list_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  right
  intro g row_ptrs node_addrs rows visited_set X adjacency vertex_count_2 vertex after_set after_values edge_value row_head next row row_node_addrs done_addrs rest_addrs done rest neighbor H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  Exists after_set done_addrs rest_addrs done rest
  rw[←H11]
  entailer!

private noncomputable def canonical_dfs_adjacency_list_entail_wit_8_2 : Prop :=
  letI : CEnv := DFS_adjacency_list_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (read_set : (Int -> Prop)) (read_values : (List Int)) (edge_value : Int) (row_head : Int) (next : Int) (row : (List Int)) (row_node_addrs : (List Int)) (done_addrs : (List Int)) (rest_addrs : (List Int)) (done : (List Int)) (rest : (List Int)) (neighbor : Int) ,
forall (PreH1 : (((@Znth Int) (neighbor) (read_values) ((0 : Int))) ≠ (0 : Int))) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : ((0 : Int) < vertex_count_2)) (PreH4 : (vertex_count_2 < INT_MAX)) (PreH5 : (ZSimpleGraph.vertex_valid g vertex)) (PreH6 : (ZSimpleGraph.vertex_valid g neighbor)) (PreH7 : ((0 : Int) <= vertex)) (PreH8 : (vertex < vertex_count_2)) (PreH9 : ((0 : Int) <= neighbor)) (PreH10 : (neighbor < vertex_count_2)) (PreH11 : (edge_value ≠ (0 : Int))) (PreH12 : (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))))) (PreH13 : (row_node_addrs = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))))) (PreH14 : (row = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) (PreH15 : (row_node_addrs = (done_addrs ++ (edge_value :: rest_addrs)))) (PreH16 : (row = (done ++ (neighbor :: rest)))) (PreH17 : (((@Zlength Int) (done_addrs)) = ((@Zlength Int) (done)))) (PreH18 : (DFSAdjacencyList.visited_extension visited_set read_set)) (PreH19 : (read_set vertex)) (PreH20 : (DFSAdjacencyList.all_visited done read_set)) (PreH21 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (read_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X)) (PreH22 : (ZSimpleGraph.visited_values g read_values read_set)) ,
  (((adjacency + (vertex * sizeof(PTR)))) # Ptr |-> (row_head))
  ** (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg row_head edge_value done_addrs done)
  ** ((&((edge_value # "list")  ->ₛ "data")) # Int |-> (neighbor))
  ** ((&((edge_value # "list")  ->ₛ "next")) # Ptr |-> (next))
  ** (DFSAdjacencyList.addressed_sll next rest_addrs rest)
  ** (((visited_2 + (neighbor * sizeof(INT)))) # Int |-> (((@Znth Int) (neighbor) (read_values) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i visited_2 neighbor (0 : Int) vertex_count_2 read_values)
|--
  EX next_set : (Int -> Prop), EX next_values : (List Int), EX row_head_2 : Int, EX next_2 : Int, EX row_2 : (List Int), EX row_node_addrs_2 : (List Int), EX done_addrs_2 : (List Int), EX rest_addrs_2 : (List Int), EX done_2 : (List Int), EX rest_2 : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (ZSimpleGraph.vertex_valid g neighbor) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (edge_value ≠ (0 : Int)) ” &&
  “ (row_head_2 = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int)))) ” &&
  “ (row_node_addrs_2 = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int)))) ” &&
  “ (row_2 = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ” &&
  “ (row_node_addrs_2 = (done_addrs_2 ++ (edge_value :: rest_addrs_2))) ” &&
  “ (row_2 = (done_2 ++ (neighbor :: rest_2))) ” &&
  “ (((@Zlength Int) (done_addrs_2)) = ((@Zlength Int) (done_2))) ” &&
  “ (DFSAdjacencyList.visited_extension visited_set next_set) ” &&
  “ (next_set vertex) ” &&
  “ (DFSAdjacencyList.all_visited (done_2 ++ (neighbor :: (@List.nil Int))) next_set) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (next_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g next_values next_set) ”
  &&  (((adjacency + (vertex * sizeof(PTR)))) # Ptr |-> (row_head_2))
  ** (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg row_head_2 edge_value done_addrs_2 done_2)
  ** ((&((edge_value # "list")  ->ₛ "data")) # Int |-> (neighbor))
  ** ((&((edge_value # "list")  ->ₛ "next")) # Ptr |-> (next_2))
  ** (DFSAdjacencyList.addressed_sll next_2 rest_addrs_2 rest_2)
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 next_values)
) ∨
(
forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (read_set : (Int -> Prop)) (read_values : (List Int)) (edge_value : Int) (row_head : Int) (next : Int) (row : (List Int)) (row_node_addrs : (List Int)) (done_addrs : (List Int)) (rest_addrs : (List Int)) (done : (List Int)) (rest : (List Int)) (neighbor : Int) ,
forall (PreH1 : (((@Znth Int) (neighbor) (read_values) ((0 : Int))) <= INT_MAX)) (PreH2 : (((@Znth Int) (neighbor) (read_values) ((0 : Int))) >= INT_MIN)) (PreH3 : (((@Znth Int) (neighbor) (read_values) ((0 : Int))) ≠ (0 : Int))) (PreH4 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH5 : ((0 : Int) < vertex_count_2)) (PreH6 : (vertex_count_2 < INT_MAX)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex)) (PreH8 : (ZSimpleGraph.vertex_valid g neighbor)) (PreH9 : ((0 : Int) <= vertex)) (PreH10 : (vertex < vertex_count_2)) (PreH11 : ((0 : Int) <= neighbor)) (PreH12 : (neighbor < vertex_count_2)) (PreH13 : (edge_value ≠ (0 : Int))) (PreH14 : (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))))) (PreH15 : (row_node_addrs = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))))) (PreH16 : (row = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) (PreH17 : (row_node_addrs = (done_addrs ++ (edge_value :: rest_addrs)))) (PreH18 : (row = (done ++ (neighbor :: rest)))) (PreH19 : (((@Zlength Int) (done_addrs)) = ((@Zlength Int) (done)))) (PreH20 : (DFSAdjacencyList.visited_extension visited_set read_set)) (PreH21 : (read_set vertex)) (PreH22 : (DFSAdjacencyList.all_visited done read_set)) (PreH23 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (read_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X)) (PreH24 : (ZSimpleGraph.visited_values g read_values read_set)) ,
  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg row_head edge_value done_addrs done)
  ** (DFSAdjacencyList.addressed_sll next rest_addrs rest)
  ** (((visited_2 + (neighbor * sizeof(INT)))) # Int |-> (((@Znth Int) (neighbor) (read_values) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i visited_2 neighbor (0 : Int) vertex_count_2 read_values)
|--
  EX next_set : (Int -> Prop), EX next_values : (List Int), EX done_addrs_2 : (List Int), EX rest_addrs_2 : (List Int), EX done_2 : (List Int), EX rest_2 : (List Int),
  “ (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int)))) ” &&
  “ (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int)))) ” &&
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (ZSimpleGraph.vertex_valid g neighbor) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (edge_value ≠ (0 : Int)) ” &&
  “ (((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))) = (done_addrs_2 ++ (edge_value :: rest_addrs_2))) ” &&
  “ (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))) = (done_2 ++ (neighbor :: rest_2))) ” &&
  “ (((@Zlength Int) (done_addrs_2)) = ((@Zlength Int) (done_2))) ” &&
  “ (DFSAdjacencyList.visited_extension visited_set next_set) ” &&
  “ (next_set vertex) ” &&
  “ (DFSAdjacencyList.all_visited (done_2 ++ (neighbor :: (@List.nil Int))) next_set) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (next_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g next_values next_set) ”
  &&  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))) edge_value done_addrs_2 done_2)
  ** (DFSAdjacencyList.addressed_sll next rest_addrs_2 rest_2)
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 next_values)
)

theorem proof_of_dfs_adjacency_list_entail_wit_8_2 : SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_list_goal.dfs_adjacency_list_entail_wit_8_2 := by
  change canonical_dfs_adjacency_list_entail_wit_8_2
  unfold canonical_dfs_adjacency_list_entail_wit_8_2
  letI : CEnv := DFS_adjacency_list_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  right
  intro g row_ptrs node_addrs rows visited_set X adjacency vertex_count_2 visited_2 vertex read_set read_values edge_value row_head next row row_node_addrs done_addrs rest_addrs done rest neighbor H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24
  have hv:read_set neighbor := (visited_bit g read_values read_set neighbor H24 H8).mp H3
  have hs:=visited_snoc done neighbor read_set read_set H22 (fun _ h=>h) hv
  have ha:=naive_C_Rules.IntArray.missing_i_merge_to_full visited_2 neighbor vertex_count_2 (Znth neighbor read_values 0) read_values ⟨H11,H12⟩
  rw[replace_Znth_Znth] at ha
  sep_apply ha
  Exists read_set read_values done_addrs rest_addrs done rest
  rw[←H14]
  entailer!

private noncomputable def canonical_dfs_adjacency_list_entail_wit_9 : Prop :=
  letI : CEnv := DFS_adjacency_list_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (next_set : (Int -> Prop)) (next_values : (List Int)) (edge_value : Int) (row_head : Int) (next : Int) (row : (List Int)) (row_node_addrs : (List Int)) (done_addrs : (List Int)) (rest_addrs : (List Int)) (done : (List Int)) (rest : (List Int)) (neighbor : Int) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex)) (PreH5 : (ZSimpleGraph.vertex_valid g neighbor)) (PreH6 : ((0 : Int) <= vertex)) (PreH7 : (vertex < vertex_count_2)) (PreH8 : ((0 : Int) <= neighbor)) (PreH9 : (neighbor < vertex_count_2)) (PreH10 : (edge_value ≠ (0 : Int))) (PreH11 : (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))))) (PreH12 : (row_node_addrs = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))))) (PreH13 : (row = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) (PreH14 : (row_node_addrs = (done_addrs ++ (edge_value :: rest_addrs)))) (PreH15 : (row = (done ++ (neighbor :: rest)))) (PreH16 : (((@Zlength Int) (done_addrs)) = ((@Zlength Int) (done)))) (PreH17 : (DFSAdjacencyList.visited_extension visited_set next_set)) (PreH18 : (next_set vertex)) (PreH19 : (DFSAdjacencyList.all_visited (done ++ (neighbor :: (@List.nil Int))) next_set)) (PreH20 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (next_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X)) (PreH21 : (ZSimpleGraph.visited_values g next_values next_set)) ,
  (((adjacency + (vertex * sizeof(PTR)))) # Ptr |-> (row_head))
  ** (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg row_head edge_value done_addrs done)
  ** ((&((edge_value # "list")  ->ₛ "data")) # Int |-> (neighbor))
  ** ((&((edge_value # "list")  ->ₛ "next")) # Ptr |-> (next))
  ** (DFSAdjacencyList.addressed_sll next rest_addrs rest)
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 next_values)
|--
  EX loop_set : (Int -> Prop), EX loop_values : (List Int), EX row_head_2 : Int, EX row_2 : (List Int), EX row_node_addrs_2 : (List Int), EX done_addrs_2 : (List Int), EX todo_addrs : (List Int), EX done_2 : (List Int), EX todo : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ (row_head_2 = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int)))) ” &&
  “ (row_node_addrs_2 = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int)))) ” &&
  “ (row_2 = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ” &&
  “ (row_node_addrs_2 = (done_addrs_2 ++ todo_addrs)) ” &&
  “ (row_2 = (done_2 ++ todo)) ” &&
  “ (((@Zlength Int) (done_addrs_2)) = ((@Zlength Int) (done_2))) ” &&
  “ (DFSAdjacencyList.visited_extension visited_set loop_set) ” &&
  “ (loop_set vertex) ” &&
  “ (DFSAdjacencyList.all_visited done_2 loop_set) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (loop_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g loop_values loop_set) ”
  &&  (((adjacency + (vertex * sizeof(PTR)))) # Ptr |-> (row_head_2))
  ** (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg row_head_2 next done_addrs_2 done_2)
  ** (DFSAdjacencyList.addressed_sll next todo_addrs todo)
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 loop_values)
) ∨
(
forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (vertex : Int) (next_set : (Int -> Prop)) (next_values : (List Int)) (edge_value : Int) (row_head : Int) (next : Int) (row : (List Int)) (row_node_addrs : (List Int)) (done_addrs : (List Int)) (rest_addrs : (List Int)) (done : (List Int)) (rest : (List Int)) (neighbor : Int) ,
forall (PreH1 : (neighbor <= INT_MAX)) (PreH2 : (neighbor >= INT_MIN)) (PreH3 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH4 : ((0 : Int) < vertex_count_2)) (PreH5 : (vertex_count_2 < INT_MAX)) (PreH6 : (ZSimpleGraph.vertex_valid g vertex)) (PreH7 : (ZSimpleGraph.vertex_valid g neighbor)) (PreH8 : ((0 : Int) <= vertex)) (PreH9 : (vertex < vertex_count_2)) (PreH10 : ((0 : Int) <= neighbor)) (PreH11 : (neighbor < vertex_count_2)) (PreH12 : (edge_value ≠ (0 : Int))) (PreH13 : (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))))) (PreH14 : (row_node_addrs = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))))) (PreH15 : (row = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) (PreH16 : (row_node_addrs = (done_addrs ++ (edge_value :: rest_addrs)))) (PreH17 : (row = (done ++ (neighbor :: rest)))) (PreH18 : (((@Zlength Int) (done_addrs)) = ((@Zlength Int) (done)))) (PreH19 : (DFSAdjacencyList.visited_extension visited_set next_set)) (PreH20 : (next_set vertex)) (PreH21 : (DFSAdjacencyList.all_visited (done ++ (neighbor :: (@List.nil Int))) next_set)) (PreH22 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (next_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X)) (PreH23 : (ZSimpleGraph.visited_values g next_values next_set)) ,
  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg row_head edge_value done_addrs done)
  ** ((&((edge_value # "list")  ->ₛ "data")) # Int |-> (neighbor))
  ** ((&((edge_value # "list")  ->ₛ "next")) # Ptr |-> (next))
  ** (DFSAdjacencyList.addressed_sll next rest_addrs rest)
|--
  EX loop_set : (Int -> Prop), EX done_addrs_2 : (List Int), EX todo_addrs : (List Int), EX done_2 : (List Int), EX todo : (List Int),
  “ (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int)))) ” &&
  “ (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int)))) ” &&
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ (((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))) = (done_addrs_2 ++ todo_addrs)) ” &&
  “ (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))) = (done_2 ++ todo)) ” &&
  “ (((@Zlength Int) (done_addrs_2)) = ((@Zlength Int) (done_2))) ” &&
  “ (DFSAdjacencyList.visited_extension visited_set loop_set) ” &&
  “ (loop_set vertex) ” &&
  “ (DFSAdjacencyList.all_visited done_2 loop_set) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (loop_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g next_values loop_set) ”
  &&  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))) next done_addrs_2 done_2)
  ** (DFSAdjacencyList.addressed_sll next todo_addrs todo)
)

theorem proof_of_dfs_adjacency_list_entail_wit_9 : SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_list_goal.dfs_adjacency_list_entail_wit_9 := by
  change canonical_dfs_adjacency_list_entail_wit_9
  unfold canonical_dfs_adjacency_list_entail_wit_9
  letI : CEnv := DFS_adjacency_list_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  right
  intro g row_ptrs node_addrs rows visited_set X adjacency vertex_count_2 vertex next_set next_values edge_value row_head next row row_node_addrs done_addrs rest_addrs done rest neighbor H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23
  sep_apply (node_seg edge_value next neighbor H12)
  sep_apply (seg_append row_head edge_value next done_addrs [edge_value] done [neighbor])
  have hlen:Zlength (done_addrs++[edge_value])=Zlength (done++[neighbor]) := by
    simp only[Zlength_app,Zlength_cons,Zlength_nil];omega
  have ha:Znth vertex node_addrs []=(done_addrs++[edge_value])++rest_addrs := by
    rw[←H14,H16];simp only[List.append_assoc,List.cons_append,List.nil_append]
  have hv:Znth vertex rows []=(done++[neighbor])++rest := by
    rw[←H15,H17];simp only[List.append_assoc,List.cons_append,List.nil_append]
  Exists next_set (done_addrs++[edge_value]) rest_addrs (done++[neighbor]) rest
  rw[←H13]
  entailer!

private noncomputable def canonical_dfs_adjacency_list_return_wit_1 : Prop :=
  letI : CEnv := DFS_adjacency_list_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (loop_set : (Int -> Prop)) (loop_values : (List Int)) (edge_value : Int) (row_head : Int) (row : (List Int)) (row_node_addrs : (List Int)) (done_addrs : (List Int)) (todo_addrs : (List Int)) (done : (List Int)) (todo : (List Int)) ,
forall (PreH1 : (edge_value = (0 : Int))) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : ((0 : Int) < vertex_count_2)) (PreH4 : (vertex_count_2 < INT_MAX)) (PreH5 : (ZSimpleGraph.vertex_valid g vertex)) (PreH6 : ((0 : Int) <= vertex)) (PreH7 : (vertex < vertex_count_2)) (PreH8 : (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))))) (PreH9 : (row_node_addrs = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))))) (PreH10 : (row = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) (PreH11 : (row_node_addrs = (done_addrs ++ todo_addrs))) (PreH12 : (row = (done ++ todo))) (PreH13 : (((@Zlength Int) (done_addrs)) = ((@Zlength Int) (done)))) (PreH14 : (DFSAdjacencyList.visited_extension visited_set loop_set)) (PreH15 : (loop_set vertex)) (PreH16 : (DFSAdjacencyList.all_visited done loop_set)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (loop_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X)) (PreH18 : (ZSimpleGraph.visited_values g loop_values loop_set)) ,
  (((adjacency + (vertex * sizeof(PTR)))) # Ptr |-> (row_head))
  ** (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg row_head edge_value done_addrs done)
  ** (DFSAdjacencyList.addressed_sll edge_value todo_addrs todo)
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 loop_values)
|--
  EX low_visited_set : (Int -> Prop),
  “ (DFSAdjacencyList.visited_extension visited_set low_visited_set) ” &&
  “ (low_visited_set vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (low_visited_set)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit) ( Unit.unit )) X) ”
  &&  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows)
  ** (DFSAdjacencyList.visited visited_2 g low_visited_set)
) ∨
(
forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (loop_set : (Int -> Prop)) (loop_values : (List Int)) (edge_value : Int) (row_head : Int) (row : (List Int)) (row_node_addrs : (List Int)) (done_addrs : (List Int)) (todo_addrs : (List Int)) (done : (List Int)) (todo : (List Int)) ,
forall (PreH1 : (edge_value = (0 : Int))) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : ((0 : Int) < vertex_count_2)) (PreH4 : (vertex_count_2 < INT_MAX)) (PreH5 : (ZSimpleGraph.vertex_valid g vertex)) (PreH6 : ((0 : Int) <= vertex)) (PreH7 : (vertex < vertex_count_2)) (PreH8 : (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))))) (PreH9 : (row_node_addrs = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))))) (PreH10 : (row = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) (PreH11 : (row_node_addrs = (done_addrs ++ todo_addrs))) (PreH12 : (row = (done ++ todo))) (PreH13 : (((@Zlength Int) (done_addrs)) = ((@Zlength Int) (done)))) (PreH14 : (DFSAdjacencyList.visited_extension visited_set loop_set)) (PreH15 : (loop_set vertex)) (PreH16 : (DFSAdjacencyList.all_visited done loop_set)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (loop_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X)) (PreH18 : (ZSimpleGraph.visited_values g loop_values loop_set)) ,
  (((adjacency + (vertex * sizeof(PTR)))) # Ptr |-> (row_head))
  ** (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg row_head edge_value done_addrs done)
  ** (DFSAdjacencyList.addressed_sll edge_value todo_addrs todo)
  ** (naive_C_Rules.IntArray.full visited_2 vertex_count_2 loop_values)
|--
  EX low_visited_set : (Int -> Prop),
  “ (DFSAdjacencyList.visited_extension visited_set low_visited_set) ” &&
  “ (low_visited_set vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (low_visited_set)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit) ( Unit.unit )) X) ”
  &&  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows)
  ** (DFSAdjacencyList.visited visited_2 g low_visited_set)
)

theorem proof_of_dfs_adjacency_list_return_wit_1 : SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_list_goal.dfs_adjacency_list_return_wit_1 := by
  change canonical_dfs_adjacency_list_return_wit_1
  unfold canonical_dfs_adjacency_list_return_wit_1
  letI : CEnv := DFS_adjacency_list_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  right
  intro g row_ptrs node_addrs rows visited_set X adjacency vertex_count_2 visited_2 vertex loop_set loop_values edge_value row_head row row_node_addrs done_addrs todo_addrs done todo H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  prop_apply (graph_except_model adjacency g row_ptrs node_addrs rows vertex)
  pureIntros
  have hm:adjacency_lists_model g rows := by assumption
  subst edge_value
  have hnull:=null_empty todo_addrs todo
  simp only[NULL] at hnull
  prop_apply hnull
  pureIntros
  have hn:todo_addrs=[] ∧ todo=[] := by assumption
  rcases hn with ⟨rfl,rfl⟩
  simp only[List.append_nil] at H11 H12
  have hv:all_visited (Znth vertex rows []) loop_set := by rw[←H10,H12];exact H16
  have hc:=row_complete g rows vertex loop_set hm H5 hv
  have hs:=safe_exit g vertex loop_set X H17 hc
  sep_apply (seg_sll row_head 0 done_addrs [] done [])
  simp only[List.append_nil]
  have hg:=store_merge adjacency g row_ptrs node_addrs rows vertex H5
  rw[←H8,←H9,←H10,H11,H12] at hg
  sep_apply hg
  Exists loop_set
  dsimp only[visited,DFS_adjacency_matrix_2Darray_lib.DFSAdjacencyMatrix2Darray.visited]
  Exists loop_values
  rw[←H2]
  entailer!

private noncomputable def canonical_dfs_adjacency_list_low_level_spec_entail_bind_spec : Prop :=
  letI : CEnv := DFS_adjacency_list_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
forall (B : Type) (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (c : (Unit -> ( MonadLib.StateRelMonad.M  (Int -> Prop) (B)))) (X : ((B) -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) ,
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) (B)) ((@Eq (Int -> Prop)) (visited_set)) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit (B)) ((DFSAdjacencyList.dfs_program (g) (vertex))) (c)) X) ”
  &&  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows)
  ** (DFSAdjacencyList.visited visited_2 g visited_set))
|--
  EX g_2 : G,
  EX row_ptrs_2 : (List Int),
  EX node_addrs_2 : (List (List Int)),
  EX rows_2 : (List (List Int)),
  EX visited_set_2 : (Int -> Prop),
  EX X_2 : (Unit -> ((Int -> Prop) -> Prop)),
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g_2))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g_2 vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set_2)) (DFSAdjacencyList.dfs_program (g_2) (vertex)) X_2) ”
  &&  (DFSAdjacencyList.store_graph adjacency g_2 row_ptrs_2 node_addrs_2 rows_2)
  ** (DFSAdjacencyList.visited visited_2 g_2 visited_set_2))
  **
  (  (EX low_visited_set : (Int -> Prop),
  “ (DFSAdjacencyList.visited_extension visited_set_2 low_visited_set) ” &&
  “ (low_visited_set vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (low_visited_set)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit) ( Unit.unit )) X_2) ”
  &&  (DFSAdjacencyList.store_graph adjacency g_2 row_ptrs_2 node_addrs_2 rows_2)
  ** (DFSAdjacencyList.visited visited_2 g_2 low_visited_set))
  -*
  (EX bind_visited_set : (Int -> Prop),
  “ (DFSAdjacencyList.visited_extension visited_set bind_visited_set) ” &&
  “ (bind_visited_set vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) (B)) ((@Eq (Int -> Prop)) (bind_visited_set)) ((@applyf Unit ( MonadLib.StateRelMonad.M  (Int -> Prop) (B))) (c) ( Unit.unit )) X) ”
  &&  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows)
  ** (DFSAdjacencyList.visited visited_2 g bind_visited_set)))

theorem proof_of_dfs_adjacency_list_low_level_spec_entail_bind_spec : SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_list_goal.dfs_adjacency_list_low_level_spec_entail_bind_spec := by
  change canonical_dfs_adjacency_list_low_level_spec_entail_bind_spec
  unfold canonical_dfs_adjacency_list_low_level_spec_entail_bind_spec
  letI : CEnv := DFS_adjacency_list_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro B g row_ptrs node_addrs rows visited_set c X adjacency vertex_count_2 visited_2 vertex
  pureIntros
  have hh:safeExec (Eq visited_set) (MonadLib.StateRelMonad.bind (dfs_program g vertex) c) X := by assumption
  rcases safeExec_bind (dfs_program g vertex) c (Eq visited_set) X hh with ⟨Y,hy,hcont⟩
  Exists g row_ptrs node_addrs rows visited_set Y
  entailer!
  apply Automation.apply_sepcon_adjoint_rule
  Intros low
  pureIntros
  have hr:safeExec (Eq low) (ret ()) Y := by assumption
  have hs:=hcont (Eq low) () hr
  Exists low
  entailer_with (exact hs)

private noncomputable def canonical_dfs_adjacency_list_low_level_spec_entail_high_level_spec : Prop :=
  letI : CEnv := DFS_adjacency_list_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
forall (g : G) (initial_visited_set : (Int -> Prop)) (adjacency : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) ,
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (DFSAdjacencyList.empty_visited initial_visited_set) ”
  &&  (DFSAdjacencyList.graph adjacency g)
  ** (DFSAdjacencyList.visited visited_2 g initial_visited_set))
|--
  EX g_2 : G,
  EX row_ptrs : (List Int),
  EX node_addrs : (List (List Int)),
  EX rows : (List (List Int)),
  EX visited_set : (Int -> Prop),
  EX X : (Unit -> ((Int -> Prop) -> Prop)),
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g_2))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g_2 vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyList.dfs_program (g_2) (vertex)) X) ”
  &&  (DFSAdjacencyList.store_graph adjacency g_2 row_ptrs node_addrs rows)
  ** (DFSAdjacencyList.visited visited_2 g_2 visited_set))
  **
  (  (EX low_visited_set : (Int -> Prop),
  “ (DFSAdjacencyList.visited_extension visited_set low_visited_set) ” &&
  “ (low_visited_set vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (low_visited_set)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit) ( Unit.unit )) X) ”
  &&  (DFSAdjacencyList.store_graph adjacency g_2 row_ptrs node_addrs rows)
  ** (DFSAdjacencyList.visited visited_2 g_2 low_visited_set))
  -*
  (EX high_visited_set : (Int -> Prop),
  “ forall (v : Int), ((high_visited_set v) -> (DFSAdjacencyList.is_reachable g vertex v)) ” &&
  “ forall (v : Int), ((DFSAdjacencyList.is_reachable g vertex v) -> (high_visited_set v)) ”
  &&  (DFSAdjacencyList.graph adjacency g)
  ** (DFSAdjacencyList.visited visited_2 g high_visited_set)))

theorem proof_of_dfs_adjacency_list_low_level_spec_entail_high_level_spec : SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_list_goal.dfs_adjacency_list_low_level_spec_entail_high_level_spec := by
  change canonical_dfs_adjacency_list_low_level_spec_entail_high_level_spec
  unfold canonical_dfs_adjacency_list_low_level_spec_entail_high_level_spec
  letI : CEnv := DFS_adjacency_list_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro g initial_visited_set adjacency vertex_count_2 visited_2 vertex
  pureIntros
  unfold graph graph_with_rows
  Intros rows row_ptrs node_addrs
  let Y:=result_state (Eq initial_visited_set) (dfs_program g vertex)
  have hy:safeExec (Eq initial_visited_set) (dfs_program g vertex) Y := safeExec_result_state _ _ ⟨initial_visited_set,rfl⟩
  Exists g row_ptrs node_addrs rows initial_visited_set Y
  entailer!
  apply Automation.apply_sepcon_adjoint_rule
  Intros low
  pureIntros
  have hr:safeExec (Eq low) (ret ()) Y := by assumption
  have he:empty_visited initial_visited_set := by assumption
  have hh:=safe_result_reachable g vertex initial_visited_set low he hr
  have hf:∀v,low v→is_reachable g vertex v := fun v h=>(hh v).mp h
  have hb:∀v,is_reachable g vertex v→low v := fun v h=>(hh v).mpr h
  Exists low rows row_ptrs node_addrs
  entailer!

end SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_list_proof_manual
