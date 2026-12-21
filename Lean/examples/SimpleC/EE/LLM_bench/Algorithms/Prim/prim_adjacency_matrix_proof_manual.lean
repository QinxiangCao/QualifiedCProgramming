import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false


open GraphLib MonadLib.StateRelMonad
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

private theorem merge_int (p i n value:Int) (xs:List Int) (hi:0≤i ∧ i<n):
    ((p+i*sizeof(INT)) # Int |-> value) ** naive_C_Rules.IntArray.missing_i p i 0 n xs |--
      naive_C_Rules.IntArray.full p n (replace_Znth i value xs):=
  naive_C_Rules.IntArray.missing_i_merge_to_full p i n value xs hi


private noncomputable def canonical_prim_adjacency_matrix_safety_wit_77_running : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_edge_parent : (List E)) (s : St) (i : Int) (ret : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (lowcost_prefix_sum (i) (l_lowcost)))) (PreH5 : (src = (0 : Int))) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : (growing_subgraph_state g s)) (PreH11 : (visited_matches_state g s l_visited)) (PreH12 : ((state_vertex_count (s)) = n)) (PreH13 : (selected_edges_match_state g src s l_edge_parent)) (PreH14 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH15 : (lowcost_sum_matches_state s l_lowcost)) (PreH16 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (naive_C_Rules.IntArray.full lowcost n l_lowcost)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Int64 |-> (ret))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (naive_C_Rules.IntArray.full visited n l_visited)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
|--
  “ ((ret + (Znth i l_lowcost (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (ret + (Znth i l_lowcost (0 : Int)))) ”
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_edge_parent : (List E)) (s : St) (i : Int) (ret : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (lowcost_prefix_sum (i) (l_lowcost)))) (PreH5 : (src = (0 : Int))) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : (growing_subgraph_state g s)) (PreH11 : (visited_matches_state g s l_visited)) (PreH12 : ((state_vertex_count (s)) = n)) (PreH13 : (selected_edges_match_state g src s l_edge_parent)) (PreH14 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH15 : (lowcost_sum_matches_state s l_lowcost)) (PreH16 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (naive_C_Rules.IntArray.full lowcost n l_lowcost)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Int64 |-> (ret))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (naive_C_Rules.IntArray.full visited n l_visited)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
|--
  “ ((ret + (Znth i l_lowcost (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (ret + (Znth i l_lowcost (0 : Int)))) ”
)

theorem proof_of_prim_adjacency_matrix_safety_wit_77_running : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_goal.prim_adjacency_matrix_safety_wit_77_running := by
  change canonical_prim_adjacency_matrix_safety_wit_77_running
  unfold canonical_prim_adjacency_matrix_safety_wit_77_running
  right
  intro matrix g src X n graph l_visited l_lowcost l_edge_parent s i ret visited lowcost H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have hm_heap:
    (naive_C_Rules.IntArray.full lowcost n l_lowcost)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Int64 |-> (ret))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (naive_C_Rules.IntArray.full visited n l_visited)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
    |-- “ adjacency_matrix_model n matrix g 1000000000 ” := by
    unfold GraphMatrixPtr.store_graph
    entailer!
  have hlen_heap:
    (naive_C_Rules.IntArray.full lowcost n l_lowcost)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Int64 |-> (ret))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "graph" ) )) # Ptr |-> (graph))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (naive_C_Rules.IntArray.full visited n l_visited)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
    |-- “ Zlength l_lowcost=n ” := by
    prop_apply (naive_C_Rules.IntArray.full_Zlength lowcost n l_lowcost)
    entailer!
  intro heap hh
  have hm:=hm_heap heap hh
  have hlen:=hlen_heap heap hh
  have hb:=H15.2 i (by rw[hlen];omega)
  have hp0 : ((ret + (Znth i l_lowcost (0 : Int))) <= 9223372036854775807) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H5,H12] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : ((-9223372036854775808) <= (ret + (Znth i l_lowcost (0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H5,H12] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_prim_adjacency_matrix_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (retval : Int) ,
forall (PreH1 : (src = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (prim_input_weight_bound n 1000000000)) (PreH5 : (PrimEnv g src)) (PreH6 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (naive_C_Rules.IntArray.undef_full retval n)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (naive_C_Rules.IntArray.seg retval (0 : Int) (0 : Int) ((@repeat_Z Int) ((0 : Int)) ((0 : Int))))
  ** (naive_C_Rules.IntArray.undef_seg retval (0 : Int) n)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
) ∨
(
forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) ,
forall (PreH1 : (src = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (prim_input_weight_bound n 1000000000)) (PreH5 : (PrimEnv g src)) (PreH6 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  TT && emp 
|--
  “ (((@repeat_Z Int) ((0 : Int)) ((0 : Int))) = (@List.nil Int)) ”
  &&  emp
)

theorem proof_of_prim_adjacency_matrix_entail_wit_1 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_goal.prim_adjacency_matrix_entail_wit_1 := by
  change canonical_prim_adjacency_matrix_entail_wit_1
  unfold canonical_prim_adjacency_matrix_entail_wit_1
  right
  intro g src X n H1 H2 H3 H4 H5 H6
  intro heap hh
  have hsp:
    TT && emp
    |-- emp := by
    try simp only[H1]
    exact fun _ h=>h.2
  have hp0 : (((@repeat_Z Int) ((0 : Int)) ((0 : Int))) = (@List.nil Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H1] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor

private noncomputable def canonical_prim_adjacency_matrix_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (i : Int) (visited : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000)) (PreH8 : (PrimEnv g src)) (PreH9 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (naive_C_Rules.IntArray.seg visited (0 : Int) (i + 1) (((@repeat_Z Int) ((0 : Int)) (i)) ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg visited (i + 1) n)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
|--
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (naive_C_Rules.IntArray.seg visited (0 : Int) (i + 1) ((@repeat_Z Int) ((0 : Int)) ((i + 1))))
  ** (naive_C_Rules.IntArray.undef_seg visited (i + 1) n)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
) ∨
(
forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000)) (PreH8 : (PrimEnv g src)) (PreH9 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  TT && emp 
|--
  “ ((((@repeat_Z Int) ((0 : Int)) (i)) ++ ((0 : Int) :: (@List.nil Int))) = ((@repeat_Z Int) ((0 : Int)) ((i + 1)))) ”
  &&  emp
)

theorem proof_of_prim_adjacency_matrix_entail_wit_2 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_goal.prim_adjacency_matrix_entail_wit_2 := by
  change canonical_prim_adjacency_matrix_entail_wit_2
  unfold canonical_prim_adjacency_matrix_entail_wit_2
  right
  intro g src X n i H1 H2 H3 H4 H5 H6 H7 H8 H9
  intro heap hh
  have hrepeat:repeat_Z (0:Int) i++[0]=repeat_Z _ (i+1):=(naive_C_Rules.repeat_Z_tail _ i (by omega)).symm
  have hsp:
    TT && emp
    |-- emp := by
    try simp only[H4]
    exact fun _ h=>h.2
  have hp0 : ((((@repeat_Z Int) ((0 : Int)) (i)) ++ ((0 : Int) :: (@List.nil Int))) = ((@repeat_Z Int) ((0 : Int)) ((i + 1)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor

private noncomputable def canonical_prim_adjacency_matrix_entail_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (i : Int) (visited : Int) (retval : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000)) (PreH8 : (PrimEnv g src)) (PreH9 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (naive_C_Rules.IntArray.undef_full retval n)
  ** (naive_C_Rules.IntArray.seg visited (0 : Int) i ((@repeat_Z Int) ((0 : Int)) (i)))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (naive_C_Rules.IntArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** (naive_C_Rules.IntArray.seg retval (0 : Int) (0 : Int) ((@repeat_Z Int) (1000000000) ((0 : Int))))
  ** (naive_C_Rules.IntArray.undef_seg retval (0 : Int) n)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
) ∨
(
forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000)) (PreH8 : (PrimEnv g src)) (PreH9 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  TT && emp 
|--
  “ (((@repeat_Z Int) ((0 : Int)) (i)) = ((@repeat_Z Int) ((0 : Int)) (n))) ” &&
  “ (((@repeat_Z Int) (1000000000) ((0 : Int))) = (@List.nil Int)) ”
  &&  emp
)

theorem proof_of_prim_adjacency_matrix_entail_wit_3 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_goal.prim_adjacency_matrix_entail_wit_3 := by
  change canonical_prim_adjacency_matrix_entail_wit_3
  unfold canonical_prim_adjacency_matrix_entail_wit_3
  right
  intro g src X n i H1 H2 H3 H4 H5 H6 H7 H8 H9
  intro heap hh
  have hi:i=n:=by omega
  have hsp:
    TT && emp
    |-- emp := by
    try simp only[H4,hi]
    exact fun _ h=>h.2
  have hp0 : (((@repeat_Z Int) ((0 : Int)) (i)) = ((@repeat_Z Int) ((0 : Int)) (n))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,hi] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : (((@repeat_Z Int) (1000000000) ((0 : Int))) = (@List.nil Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,hi] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor

private noncomputable def canonical_prim_adjacency_matrix_entail_wit_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (i : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000)) (PreH8 : (PrimEnv g src)) (PreH9 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (naive_C_Rules.IntArray.seg lowcost (0 : Int) (i + 1) (((@repeat_Z Int) (1000000000) (i)) ++ (1000000000 :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg lowcost (i + 1) n)
  ** (naive_C_Rules.IntArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
|--
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (naive_C_Rules.IntArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** (naive_C_Rules.IntArray.seg lowcost (0 : Int) (i + 1) ((@repeat_Z Int) (1000000000) ((i + 1))))
  ** (naive_C_Rules.IntArray.undef_seg lowcost (i + 1) n)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
) ∨
(
forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000)) (PreH8 : (PrimEnv g src)) (PreH9 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  TT && emp 
|--
  “ ((((@repeat_Z Int) (1000000000) (i)) ++ (1000000000 :: (@List.nil Int))) = ((@repeat_Z Int) (1000000000) ((i + 1)))) ”
  &&  emp
)

theorem proof_of_prim_adjacency_matrix_entail_wit_4 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_goal.prim_adjacency_matrix_entail_wit_4 := by
  change canonical_prim_adjacency_matrix_entail_wit_4
  unfold canonical_prim_adjacency_matrix_entail_wit_4
  right
  intro g src X n i H1 H2 H3 H4 H5 H6 H7 H8 H9
  intro heap hh
  have hrepeat:repeat_Z (1000000000:Int) i++[1000000000]=repeat_Z _ (i+1):=(naive_C_Rules.repeat_Z_tail _ i (by omega)).symm
  have hsp:
    TT && emp
    |-- emp := by
    try simp only[H4]
    exact fun _ h=>h.2
  have hp0 : ((((@repeat_Z Int) (1000000000) (i)) ++ (1000000000 :: (@List.nil Int))) = ((@repeat_Z Int) (1000000000) ((i + 1)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor

private noncomputable def canonical_prim_adjacency_matrix_entail_wit_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (i : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000)) (PreH8 : (PrimEnv g src)) (PreH9 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.IntArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** (naive_C_Rules.IntArray.seg lowcost (0 : Int) i ((@repeat_Z Int) (1000000000) (i)))
  ** (naive_C_Rules.IntArray.undef_seg lowcost i n)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
|--
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  ((( &( "i" ) )) # Int |-> (n))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** (naive_C_Rules.IntArray.full lowcost n ((@repeat_Z Int) (1000000000) (n)))
) ∨
(
forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000)) (PreH8 : (PrimEnv g src)) (PreH9 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  TT && emp 
|--
  “ (((@repeat_Z Int) (1000000000) (i)) = ((@repeat_Z Int) (1000000000) (n))) ”
  &&  emp
)

theorem proof_of_prim_adjacency_matrix_entail_wit_5 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_goal.prim_adjacency_matrix_entail_wit_5 := by
  change canonical_prim_adjacency_matrix_entail_wit_5
  unfold canonical_prim_adjacency_matrix_entail_wit_5
  right
  intro g src X n i H1 H2 H3 H4 H5 H6 H7 H8 H9
  intro heap hh
  have hi:i=n:=by omega
  have hsp:
    TT && emp
    |-- emp := by
    try simp only[H4,hi]
    exact fun _ h=>h.2
  have hp0 : (((@repeat_Z Int) (1000000000) (i)) = ((@repeat_Z Int) (1000000000) (n))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,hi] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor

private noncomputable def canonical_prim_adjacency_matrix_entail_wit_7_boot : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (i : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (i = (0 : Int))) (PreH3 : (src = (0 : Int))) (PreH4 : (2 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (prim_input_weight_bound n 1000000000)) (PreH7 : (PrimEnv g src)) (PreH8 : (src = (0 : Int))) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** (naive_C_Rules.IntArray.full lowcost n ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))
|--
  EX l_visited : (List Int), EX l_lowcost : (List Int), EX l_edge_parent : (List E), EX s : St,
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= 1000000000) ” &&
  “ (1000000000 <= INT_MAX) ” &&
  “ (i = (0 : Int)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ” &&
  “ (((0 : Int) = (0 : Int)) -> ((1000000000 = 1000000000) ∧ ((-1) = (-1)))) ” &&
  “ ((1 <= (0 : Int)) -> ((1000000000 = (0 : Int)) ∧ ((-1) = (0 : Int)))) ” &&
  “ (((-1) ≠ (-1)) -> (((0 : Int) <= (-1)) ∧ ((-1) < (0 : Int)))) ” &&
  “ (l_lowcost = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost) ” &&
  “ (l_edge_parent = (default_edge_list (n))) ” &&
  “ (l_visited = ((@repeat_Z Int) ((0 : Int)) (n))) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
) ∨
(
forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (i = (0 : Int))) (PreH3 : (src = (0 : Int))) (PreH4 : (2 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (prim_input_weight_bound n 1000000000)) (PreH7 : (PrimEnv g src)) (PreH8 : (src = (0 : Int))) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) ,
  TT && emp 
|--
  EX s : St,
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ (INT_MIN <= 1000000000) ” &&
  “ (1000000000 <= INT_MAX) ” &&
  “ (((0 : Int) = (0 : Int)) -> ((1000000000 = 1000000000) ∧ ((-1) = (-1)))) ” &&
  “ ((1 <= (0 : Int)) -> ((1000000000 = (0 : Int)) ∧ ((-1) = (0 : Int)))) ” &&
  “ (((-1) ≠ (-1)) -> (((0 : Int) <= (-1)) ∧ ((-1) < (0 : Int)))) ” &&
  “ (lowcost_values_in_range 1000000000 ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ”
  &&  emp
)

theorem proof_of_prim_adjacency_matrix_entail_wit_7_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_goal.prim_adjacency_matrix_entail_wit_7_boot := by
  change canonical_prim_adjacency_matrix_entail_wit_7_boot
  unfold canonical_prim_adjacency_matrix_entail_wit_7_boot
  right
  intro g src X n i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13
  intro heap hh
  have hlow:=init_lowcost_values_in_range n 1000000000 (by omega) (by omega)
  have hsp:
    TT && emp
    |-- emp := by
    try simp only[H2,H3,H8]
    exact fun _ h=>h.2
  have hp0 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H2,H3,H8] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H2,H3,H8] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H2,H3,H8] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : (INT_MIN <= 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H2,H3,H8] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : (1000000000 <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H2,H3,H8] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : (((0 : Int) = (0 : Int)) -> ((1000000000 = 1000000000) ∧ ((-1) = (-1)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H2,H3,H8] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : ((1 <= (0 : Int)) -> ((1000000000 = (0 : Int)) ∧ ((-1) = (0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H2,H3,H8] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : (((-1) ≠ (-1)) -> (((0 : Int) <= (-1)) ∧ ((-1) < (0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H2,H3,H8] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp8 : (lowcost_values_in_range 1000000000 ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H2,H3,H8] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(initSt g src), ?_⟩
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor

private noncomputable def canonical_prim_adjacency_matrix_entail_wit_8_1_boot : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : ((Znth j l_lowcost (0 : Int)) < min)) (PreH2 : ((Znth j l_visited (0 : Int)) = (0 : Int))) (PreH3 : (j < n)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (src = (0 : Int))) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (i = (0 : Int))) (PreH16 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) (PreH17 : ((j = (0 : Int)) -> ((min = 1000000000) ∧ (minIndex = (-1))))) (PreH18 : ((1 <= j) -> ((min = (0 : Int)) ∧ (minIndex = (0 : Int))))) (PreH19 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) (PreH20 : (l_lowcost = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH21 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH22 : (l_edge_parent = (default_edge_list (n)))) (PreH23 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) ,
  (naive_C_Rules.IntArray.full lowcost n l_lowcost)
  ** (naive_C_Rules.IntArray.full visited n l_visited)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
|--
  EX l_visited_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_2 : St,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= (Znth j l_lowcost (0 : Int))) ” &&
  “ ((Znth j l_lowcost (0 : Int)) <= INT_MAX) ” &&
  “ (i = (0 : Int)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ” &&
  “ (((j + 1) = (0 : Int)) -> (((Znth j l_lowcost (0 : Int)) = 1000000000) ∧ (j = (-1)))) ” &&
  “ ((1 <= (j + 1)) -> (((Znth j l_lowcost (0 : Int)) = (0 : Int)) ∧ (j = (0 : Int)))) ” &&
  “ ((j ≠ (-1)) -> (((0 : Int) <= j) ∧ (j < (j + 1)))) ” &&
  “ (l_lowcost_2 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ (l_edge_parent_2 = (default_edge_list (n))) ” &&
  “ (l_visited_2 = ((@repeat_Z Int) ((0 : Int)) (n))) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited_2)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
) ∨
(
forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) ,
forall (PreH1 : ((Znth j l_lowcost (0 : Int)) < min)) (PreH2 : ((Znth j l_visited (0 : Int)) = (0 : Int))) (PreH3 : (j < n)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (src = (0 : Int))) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (i = (0 : Int))) (PreH16 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) (PreH17 : ((j = (0 : Int)) -> ((min = 1000000000) ∧ (minIndex = (-1))))) (PreH18 : ((1 <= j) -> ((min = (0 : Int)) ∧ (minIndex = (0 : Int))))) (PreH19 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) (PreH20 : (l_lowcost = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH21 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH22 : (l_edge_parent = (default_edge_list (n)))) (PreH23 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) ,
  TT && emp 
|--
  EX s_2 : St,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ (INT_MIN <= (Znth j ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) (0 : Int))) ” &&
  “ ((Znth j ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) (0 : Int)) <= INT_MAX) ” &&
  “ (((j + 1) = (0 : Int)) -> (((Znth j ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) (0 : Int)) = 1000000000) ∧ (j = (-1)))) ” &&
  “ ((1 <= (j + 1)) -> (((Znth j ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) (0 : Int)) = (0 : Int)) ∧ (j = (0 : Int)))) ” &&
  “ ((j ≠ (-1)) -> (((0 : Int) <= j) ∧ (j < (j + 1)))) ” &&
  “ (lowcost_values_in_range 1000000000 ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ”
  &&  emp
)

theorem proof_of_prim_adjacency_matrix_entail_wit_8_1_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_goal.prim_adjacency_matrix_entail_wit_8_1_boot := by
  change canonical_prim_adjacency_matrix_entail_wit_8_1_boot
  unfold canonical_prim_adjacency_matrix_entail_wit_8_1_boot
  right
  intro g src X n l_visited l_lowcost l_edge_parent s j i min minIndex H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23
  intro heap hh
  have hinitlen:Zlength (repeat_Z (1000000000:Int) n)=n:=by simp only[repeat_Z,Zlength,List.length_replicate,Int.ofNat_eq_coe];omega
  have hllen:Zlength l_lowcost=n:=by rw[H20,Zlength_replace_Znth,hinitlen]
  have hb:=H21 j (by rw[hllen];omega)
  have hzero:Znth 0 l_lowcost 0=0:=by rw[H20,Znth_replace_Znth_Same 0 _ 0 0 (by rw[hinitlen];omega)]
  have hj:j=0:=by by_contra hn;have hx:=H18 (by omega);omega
  have hz:Znth j l_lowcost 0=0:=by rw[hj,hzero]
  have hz2:Znth j (replace_Znth 0 (0:Int) (repeat_Z 1000000000 n)) 0=0:=by simpa only[H20] using hz
  have hsp:
    TT && emp
    |-- emp := by
    try simp only[H8,H15,H20,H22,H23,hj]
    exact fun _ h=>h.2
  have hp0 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H15,H20,H22,H23,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : ((j + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H15,H20,H22,H23,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : (INT_MIN <= (Znth j ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H15,H20,H22,H23,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : ((Znth j ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) (0 : Int)) <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H15,H20,H22,H23,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : (((j + 1) = (0 : Int)) -> (((Znth j ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) (0 : Int)) = 1000000000) ∧ (j = (-1)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H15,H20,H22,H23,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : ((1 <= (j + 1)) -> (((Znth j ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) (0 : Int)) = (0 : Int)) ∧ (j = (0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H15,H20,H22,H23,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : ((j ≠ (-1)) -> (((0 : Int) <= j) ∧ (j < (j + 1)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H15,H20,H22,H23,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : (lowcost_values_in_range 1000000000 ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H15,H20,H22,H23,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(s), ?_⟩
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor

private noncomputable def canonical_prim_adjacency_matrix_entail_wit_8_2_boot : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : ((Znth j l_lowcost (0 : Int)) < min)) (PreH2 : ((Znth j l_visited (0 : Int)) = (0 : Int))) (PreH3 : (j < n)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (src = (0 : Int))) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i < n)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1))) X)) (PreH18 : (growing_subgraph_state g s)) (PreH19 : (visited_matches_state g s l_visited)) (PreH20 : ((state_vertex_count (s)) = i)) (PreH21 : (selected_edges_match_state g src s l_edge_parent)) (PreH22 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH23 : (lowcost_sum_matches_state s l_lowcost)) (PreH24 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH25 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000))) (PreH26 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent)) (PreH27 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH28 : ((minIndex ≠ (-1)) -> (min = ((@Znth Int) (minIndex) (l_lowcost) ((0 : Int)))))) (PreH29 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) ,
  (naive_C_Rules.IntArray.full lowcost n l_lowcost)
  ** (naive_C_Rules.IntArray.full visited n l_visited)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
|--
  EX l_visited_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_2 : St,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= (Znth j l_lowcost (0 : Int))) ” &&
  “ ((Znth j l_lowcost (0 : Int)) <= INT_MAX) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_2)) (Prim2_loop (g) ((i - 1))) X) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited_2) ” &&
  “ ((state_vertex_count (s_2)) = i) ” &&
  “ (selected_edges_match_state g src s_2 l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost_2 l_edge_parent_2 1000000000) ” &&
  “ (lowcost_sum_matches_state s_2 l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ ((i < n) -> (candidate_vertex_exists_in_range n g s_2 l_lowcost_2 l_edge_parent_2 1000000000)) ” &&
  “ (min_vertex_in_range g s_2 (j + 1) 1000000000 j l_lowcost_2 l_edge_parent_2) ” &&
  “ ((j = (-1)) -> ((Znth j l_lowcost (0 : Int)) = 1000000000)) ” &&
  “ ((j ≠ (-1)) -> ((Znth j l_lowcost (0 : Int)) = ((@Znth Int) (j) (l_lowcost_2) ((0 : Int))))) ” &&
  “ ((j ≠ (-1)) -> (((0 : Int) <= j) ∧ (j < (j + 1)))) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited_2)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
) ∨
(
forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) ,
forall (PreH1 : ((Znth j l_lowcost (0 : Int)) < min)) (PreH2 : ((Znth j l_visited (0 : Int)) = (0 : Int))) (PreH3 : (j < n)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (src = (0 : Int))) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i < n)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1))) X)) (PreH18 : (growing_subgraph_state g s)) (PreH19 : (visited_matches_state g s l_visited)) (PreH20 : ((state_vertex_count (s)) = i)) (PreH21 : (selected_edges_match_state g src s l_edge_parent)) (PreH22 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH23 : (lowcost_sum_matches_state s l_lowcost)) (PreH24 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH25 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000))) (PreH26 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent)) (PreH27 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH28 : ((minIndex ≠ (-1)) -> (min = ((@Znth Int) (minIndex) (l_lowcost) ((0 : Int)))))) (PreH29 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) ,
  TT && emp 
|--
  EX l_edge_parent_2 : (List E), EX s_2 : St,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ (INT_MIN <= (Znth j l_lowcost (0 : Int))) ” &&
  “ ((Znth j l_lowcost (0 : Int)) <= INT_MAX) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) (((state_vertex_count (s)) - 1))) X) ” &&
  “ (selected_edges_match_state g (0 : Int) s l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s l_lowcost l_edge_parent_2 1000000000) ” &&
  “ (((state_vertex_count (s)) < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent_2 1000000000)) ” &&
  “ (min_vertex_in_range g s (j + 1) 1000000000 j l_lowcost l_edge_parent_2) ” &&
  “ ((j = (-1)) -> ((Znth j l_lowcost (0 : Int)) = 1000000000)) ” &&
  “ ((j ≠ (-1)) -> ((Znth j l_lowcost (0 : Int)) = ((@Znth Int) (j) (l_lowcost) ((0 : Int))))) ” &&
  “ ((j ≠ (-1)) -> (((0 : Int) <= j) ∧ (j < (j + 1)))) ”
  &&  emp
)

theorem proof_of_prim_adjacency_matrix_entail_wit_8_2_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_goal.prim_adjacency_matrix_entail_wit_8_2_boot := by
  change canonical_prim_adjacency_matrix_entail_wit_8_2_boot
  unfold canonical_prim_adjacency_matrix_entail_wit_8_2_boot
  left
  intro matrix g src X n graph l_visited l_lowcost l_edge_parent s j i min minIndex visited lowcost H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29
  have hm_heap:
    (naive_C_Rules.IntArray.full lowcost n l_lowcost)
  ** (naive_C_Rules.IntArray.full visited n l_visited)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
    |-- “ adjacency_matrix_model n matrix g 1000000000 ” := by
    unfold GraphMatrixPtr.store_graph
    entailer!
  have hlen_heap:
    (naive_C_Rules.IntArray.full lowcost n l_lowcost)
  ** (naive_C_Rules.IntArray.full visited n l_visited)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
    |-- “ Zlength l_lowcost=n ” := by
    prop_apply (naive_C_Rules.IntArray.full_Zlength lowcost n l_lowcost)
    entailer!
  intro heap hh
  have hm:=hm_heap heap hh
  have hlen:=hlen_heap heap hh
  have hb:=H24 j (by rw[hlen];omega)
  have hn:=min_vertex_in_range_take_current_from_arrays n matrix g s j 1000000000 min minIndex l_lowcost l_edge_parent l_visited hm H19 H22 H26 (by omega) H2 H1 H27 H28
  have hsp:
    (naive_C_Rules.IntArray.full lowcost n l_lowcost)
  ** (naive_C_Rules.IntArray.full visited n l_visited)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
    |-- (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n (l_visited))
  ** (naive_C_Rules.IntArray.full lowcost n (l_lowcost)) := by
    try simp only[H8,H20]
    cancel
  have hp0 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : ((j + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : (src = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : (2 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : (n < INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : (prim_input_weight_bound n 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp8 : (PrimEnv g src) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp9 : (INT_MIN <= (Znth j l_lowcost (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp10 : ((Znth j l_lowcost (0 : Int)) <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp11 : (1 <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp12 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp13 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((s))) (Prim2_loop (g) ((i - 1))) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp14 : (growing_subgraph_state g (s)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp15 : (visited_matches_state g (s) (l_visited)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp16 : ((state_vertex_count ((s))) = i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp17 : (selected_edges_match_state g src (s) (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp18 : (lowcost_parent_match g (s) (l_lowcost) (l_edge_parent) 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp19 : (lowcost_sum_matches_state (s) (l_lowcost)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp20 : (lowcost_values_in_range 1000000000 (l_lowcost)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp21 : ((i < n) -> (candidate_vertex_exists_in_range n g (s) (l_lowcost) (l_edge_parent) 1000000000)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp22 : (min_vertex_in_range g (s) (j + 1) 1000000000 j (l_lowcost) (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp23 : ((j = (-1)) -> ((Znth j l_lowcost (0 : Int)) = 1000000000)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp24 : ((j ≠ (-1)) -> ((Znth j l_lowcost (0 : Int)) = ((@Znth Int) (j) ((l_lowcost)) ((0 : Int))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp25 : ((j ≠ (-1)) -> (((0 : Int) <= j) ∧ (j < (j + 1)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  exact ⟨(l_visited),(l_lowcost),(l_edge_parent),(s),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hsp heap hh⟩

private noncomputable def canonical_prim_adjacency_matrix_entail_wit_8_3_boot : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : ((Znth j l_visited (0 : Int)) ≠ (0 : Int))) (PreH2 : (j < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000)) (PreH11 : (PrimEnv g src)) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (1 <= i)) (PreH15 : (i < n)) (PreH16 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1))) X)) (PreH17 : (growing_subgraph_state g s)) (PreH18 : (visited_matches_state g s l_visited)) (PreH19 : ((state_vertex_count (s)) = i)) (PreH20 : (selected_edges_match_state g src s l_edge_parent)) (PreH21 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH22 : (lowcost_sum_matches_state s l_lowcost)) (PreH23 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH24 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000))) (PreH25 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent)) (PreH26 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH27 : ((minIndex ≠ (-1)) -> (min = ((@Znth Int) (minIndex) (l_lowcost) ((0 : Int)))))) (PreH28 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) ,
  (naive_C_Rules.IntArray.full visited n l_visited)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
|--
  EX l_visited_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_2 : St,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_2)) (Prim2_loop (g) ((i - 1))) X) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited_2) ” &&
  “ ((state_vertex_count (s_2)) = i) ” &&
  “ (selected_edges_match_state g src s_2 l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost_2 l_edge_parent_2 1000000000) ” &&
  “ (lowcost_sum_matches_state s_2 l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ ((i < n) -> (candidate_vertex_exists_in_range n g s_2 l_lowcost_2 l_edge_parent_2 1000000000)) ” &&
  “ (min_vertex_in_range g s_2 (j + 1) 1000000000 minIndex l_lowcost_2 l_edge_parent_2) ” &&
  “ ((minIndex = (-1)) -> (min = 1000000000)) ” &&
  “ ((minIndex ≠ (-1)) -> (min = ((@Znth Int) (minIndex) (l_lowcost_2) ((0 : Int))))) ” &&
  “ ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < (j + 1)))) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited_2)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
) ∨
(
forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) ,
forall (PreH1 : ((Znth j l_visited (0 : Int)) ≠ (0 : Int))) (PreH2 : (j < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000)) (PreH11 : (PrimEnv g src)) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (1 <= i)) (PreH15 : (i < n)) (PreH16 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1))) X)) (PreH17 : (growing_subgraph_state g s)) (PreH18 : (visited_matches_state g s l_visited)) (PreH19 : ((state_vertex_count (s)) = i)) (PreH20 : (selected_edges_match_state g src s l_edge_parent)) (PreH21 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH22 : (lowcost_sum_matches_state s l_lowcost)) (PreH23 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH24 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000))) (PreH25 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent)) (PreH26 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH27 : ((minIndex ≠ (-1)) -> (min = ((@Znth Int) (minIndex) (l_lowcost) ((0 : Int)))))) (PreH28 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) ,
  TT && emp 
|--
  EX l_edge_parent_2 : (List E), EX s_2 : St,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) (((state_vertex_count (s)) - 1))) X) ” &&
  “ (selected_edges_match_state g (0 : Int) s l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s l_lowcost l_edge_parent_2 1000000000) ” &&
  “ (((state_vertex_count (s)) < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent_2 1000000000)) ” &&
  “ (min_vertex_in_range g s (j + 1) 1000000000 minIndex l_lowcost l_edge_parent_2) ” &&
  “ ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < (j + 1)))) ”
  &&  emp
)

theorem proof_of_prim_adjacency_matrix_entail_wit_8_3_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_goal.prim_adjacency_matrix_entail_wit_8_3_boot := by
  change canonical_prim_adjacency_matrix_entail_wit_8_3_boot
  unfold canonical_prim_adjacency_matrix_entail_wit_8_3_boot
  right
  intro g src X n l_visited l_lowcost l_edge_parent s j i min minIndex H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28
  intro heap hh
  have hno:¬candidate_vertex g s l_lowcost l_edge_parent 1000000000 j:=by
    rintro ⟨hv,hout,_⟩
    exact hout ((H18 j hv).mp H1)
  have hn:=min_vertex_in_range_skip_not_candidate g s j 1000000000 minIndex l_lowcost l_edge_parent (by omega) hno H25
  have hsp:
    TT && emp
    |-- emp := by
    try simp only[H7,H19]
    exact fun _ h=>h.2
  have hp0 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H19] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : ((j + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H19] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((s))) (Prim2_loop (g) (((state_vertex_count (s)) - 1))) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H19] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : (growing_subgraph_state g (s)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H19] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : (visited_matches_state g (s) l_visited) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H19] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : ((state_vertex_count ((s))) = (state_vertex_count (s))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H19] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : (selected_edges_match_state g (0 : Int) (s) (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H19] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : (lowcost_parent_match g (s) l_lowcost (l_edge_parent) 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H19] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp8 : (lowcost_sum_matches_state (s) l_lowcost) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H19] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp9 : (((state_vertex_count (s)) < n) -> (candidate_vertex_exists_in_range n g (s) l_lowcost (l_edge_parent) 1000000000)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H19] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp10 : (min_vertex_in_range g (s) (j + 1) 1000000000 minIndex l_lowcost (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H19] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp11 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < (j + 1)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H19] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(l_edge_parent),(s), ?_⟩
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor

private noncomputable def canonical_prim_adjacency_matrix_entail_wit_8_4_boot : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : ((Znth j l_visited (0 : Int)) ≠ (0 : Int))) (PreH2 : (j < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000)) (PreH11 : (PrimEnv g src)) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (i = (0 : Int))) (PreH15 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) (PreH16 : ((j = (0 : Int)) -> ((min = 1000000000) ∧ (minIndex = (-1))))) (PreH17 : ((1 <= j) -> ((min = (0 : Int)) ∧ (minIndex = (0 : Int))))) (PreH18 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) (PreH19 : (l_lowcost = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH20 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH21 : (l_edge_parent = (default_edge_list (n)))) (PreH22 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) ,
  (naive_C_Rules.IntArray.full visited n l_visited)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
|--
  EX l_visited_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_2 : St,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (i = (0 : Int)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ” &&
  “ (((j + 1) = (0 : Int)) -> ((min = 1000000000) ∧ (minIndex = (-1)))) ” &&
  “ ((1 <= (j + 1)) -> ((min = (0 : Int)) ∧ (minIndex = (0 : Int)))) ” &&
  “ ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < (j + 1)))) ” &&
  “ (l_lowcost_2 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ (l_edge_parent_2 = (default_edge_list (n))) ” &&
  “ (l_visited_2 = ((@repeat_Z Int) ((0 : Int)) (n))) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited_2)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
) ∨
(
forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) ,
forall (PreH1 : ((Znth j l_visited (0 : Int)) ≠ (0 : Int))) (PreH2 : (j < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000)) (PreH11 : (PrimEnv g src)) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (i = (0 : Int))) (PreH15 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) (PreH16 : ((j = (0 : Int)) -> ((min = 1000000000) ∧ (minIndex = (-1))))) (PreH17 : ((1 <= j) -> ((min = (0 : Int)) ∧ (minIndex = (0 : Int))))) (PreH18 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) (PreH19 : (l_lowcost = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH20 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH21 : (l_edge_parent = (default_edge_list (n)))) (PreH22 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) ,
  TT && emp 
|--
  EX s_2 : St,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ (((j + 1) = (0 : Int)) -> ((min = 1000000000) ∧ (minIndex = (-1)))) ” &&
  “ ((1 <= (j + 1)) -> ((min = (0 : Int)) ∧ (minIndex = (0 : Int)))) ” &&
  “ ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < (j + 1)))) ” &&
  “ (lowcost_values_in_range 1000000000 ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ”
  &&  emp
)

theorem proof_of_prim_adjacency_matrix_entail_wit_8_4_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_goal.prim_adjacency_matrix_entail_wit_8_4_boot := by
  change canonical_prim_adjacency_matrix_entail_wit_8_4_boot
  unfold canonical_prim_adjacency_matrix_entail_wit_8_4_boot
  right
  intro g src X n l_visited l_lowcost l_edge_parent s j i min minIndex H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22
  intro heap hh
  have hz:Znth j l_visited 0=0:=by rw[H22];exact Znth_repeat 0 n.toNat j
  exact False.elim (H1 hz)

private noncomputable def canonical_prim_adjacency_matrix_entail_wit_8_5_boot : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : ((Znth j l_lowcost (0 : Int)) >= min)) (PreH2 : ((Znth j l_visited (0 : Int)) = (0 : Int))) (PreH3 : (j < n)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (src = (0 : Int))) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (i = (0 : Int))) (PreH16 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) (PreH17 : ((j = (0 : Int)) -> ((min = 1000000000) ∧ (minIndex = (-1))))) (PreH18 : ((1 <= j) -> ((min = (0 : Int)) ∧ (minIndex = (0 : Int))))) (PreH19 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) (PreH20 : (l_lowcost = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH21 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH22 : (l_edge_parent = (default_edge_list (n)))) (PreH23 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) ,
  (naive_C_Rules.IntArray.full lowcost n l_lowcost)
  ** (naive_C_Rules.IntArray.full visited n l_visited)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
|--
  EX l_visited_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_2 : St,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (i = (0 : Int)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ” &&
  “ (((j + 1) = (0 : Int)) -> ((min = 1000000000) ∧ (minIndex = (-1)))) ” &&
  “ ((1 <= (j + 1)) -> ((min = (0 : Int)) ∧ (minIndex = (0 : Int)))) ” &&
  “ ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < (j + 1)))) ” &&
  “ (l_lowcost_2 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ (l_edge_parent_2 = (default_edge_list (n))) ” &&
  “ (l_visited_2 = ((@repeat_Z Int) ((0 : Int)) (n))) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited_2)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
) ∨
(
forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) ,
forall (PreH1 : ((Znth j l_lowcost (0 : Int)) >= min)) (PreH2 : ((Znth j l_visited (0 : Int)) = (0 : Int))) (PreH3 : (j < n)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (src = (0 : Int))) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (i = (0 : Int))) (PreH16 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) (PreH17 : ((j = (0 : Int)) -> ((min = 1000000000) ∧ (minIndex = (-1))))) (PreH18 : ((1 <= j) -> ((min = (0 : Int)) ∧ (minIndex = (0 : Int))))) (PreH19 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) (PreH20 : (l_lowcost = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH21 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH22 : (l_edge_parent = (default_edge_list (n)))) (PreH23 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) ,
  TT && emp 
|--
  EX s_2 : St,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ (((j + 1) = (0 : Int)) -> ((min = 1000000000) ∧ (minIndex = (-1)))) ” &&
  “ ((1 <= (j + 1)) -> ((min = (0 : Int)) ∧ (minIndex = (0 : Int)))) ” &&
  “ ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < (j + 1)))) ” &&
  “ (lowcost_values_in_range 1000000000 ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ”
  &&  emp
)

theorem proof_of_prim_adjacency_matrix_entail_wit_8_5_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_goal.prim_adjacency_matrix_entail_wit_8_5_boot := by
  change canonical_prim_adjacency_matrix_entail_wit_8_5_boot
  unfold canonical_prim_adjacency_matrix_entail_wit_8_5_boot
  right
  intro g src X n l_visited l_lowcost l_edge_parent s j i min minIndex H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23
  intro heap hh
  have hinitlen:Zlength (repeat_Z (1000000000:Int) n)=n:=by simp only[repeat_Z,Zlength,List.length_replicate,Int.ofNat_eq_coe];omega
  have hllen:Zlength l_lowcost=n:=by rw[H20,Zlength_replace_Znth,hinitlen]
  have hb:=H21 j (by rw[hllen];omega)
  have hzero:Znth 0 l_lowcost 0=0:=by rw[H20,Znth_replace_Znth_Same 0 _ 0 0 (by rw[hinitlen];omega)]
  have hj:1≤j:=by
    by_contra hn
    have hj0:j=0:=by omega
    have hx:=H17 hj0
    have hineq:=H1
    rw[hj0,hzero] at hineq
    omega
  have hm0:=H18 hj
  have hsp:
    TT && emp
    |-- emp := by
    try simp only[H8,H15,H20,H22,H23]
    exact fun _ h=>h.2
  have hp0 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H15,H20,H22,H23] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : ((j + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H15,H20,H22,H23] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : (((j + 1) = (0 : Int)) -> ((min = 1000000000) ∧ (minIndex = (-1)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H15,H20,H22,H23] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : ((1 <= (j + 1)) -> ((min = (0 : Int)) ∧ (minIndex = (0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H15,H20,H22,H23] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < (j + 1)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H15,H20,H22,H23] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : (lowcost_values_in_range 1000000000 ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H15,H20,H22,H23] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(s), ?_⟩
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor

private noncomputable def canonical_prim_adjacency_matrix_entail_wit_8_6_boot : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : ((Znth j l_lowcost (0 : Int)) >= min)) (PreH2 : ((Znth j l_visited (0 : Int)) = (0 : Int))) (PreH3 : (j < n)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (src = (0 : Int))) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i < n)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1))) X)) (PreH18 : (growing_subgraph_state g s)) (PreH19 : (visited_matches_state g s l_visited)) (PreH20 : ((state_vertex_count (s)) = i)) (PreH21 : (selected_edges_match_state g src s l_edge_parent)) (PreH22 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH23 : (lowcost_sum_matches_state s l_lowcost)) (PreH24 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH25 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000))) (PreH26 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent)) (PreH27 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH28 : ((minIndex ≠ (-1)) -> (min = ((@Znth Int) (minIndex) (l_lowcost) ((0 : Int)))))) (PreH29 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) ,
  (naive_C_Rules.IntArray.full lowcost n l_lowcost)
  ** (naive_C_Rules.IntArray.full visited n l_visited)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
|--
  EX l_visited_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_2 : St,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_2)) (Prim2_loop (g) ((i - 1))) X) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited_2) ” &&
  “ ((state_vertex_count (s_2)) = i) ” &&
  “ (selected_edges_match_state g src s_2 l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost_2 l_edge_parent_2 1000000000) ” &&
  “ (lowcost_sum_matches_state s_2 l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ ((i < n) -> (candidate_vertex_exists_in_range n g s_2 l_lowcost_2 l_edge_parent_2 1000000000)) ” &&
  “ (min_vertex_in_range g s_2 (j + 1) 1000000000 minIndex l_lowcost_2 l_edge_parent_2) ” &&
  “ ((minIndex = (-1)) -> (min = 1000000000)) ” &&
  “ ((minIndex ≠ (-1)) -> (min = ((@Znth Int) (minIndex) (l_lowcost_2) ((0 : Int))))) ” &&
  “ ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < (j + 1)))) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited_2)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
) ∨
(
forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) ,
forall (PreH1 : ((Znth j l_lowcost (0 : Int)) >= min)) (PreH2 : ((Znth j l_visited (0 : Int)) = (0 : Int))) (PreH3 : (j < n)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (src = (0 : Int))) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i < n)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1))) X)) (PreH18 : (growing_subgraph_state g s)) (PreH19 : (visited_matches_state g s l_visited)) (PreH20 : ((state_vertex_count (s)) = i)) (PreH21 : (selected_edges_match_state g src s l_edge_parent)) (PreH22 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH23 : (lowcost_sum_matches_state s l_lowcost)) (PreH24 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH25 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000))) (PreH26 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent)) (PreH27 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH28 : ((minIndex ≠ (-1)) -> (min = ((@Znth Int) (minIndex) (l_lowcost) ((0 : Int)))))) (PreH29 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) ,
  TT && emp 
|--
  EX l_edge_parent_2 : (List E), EX s_2 : St,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) (((state_vertex_count (s)) - 1))) X) ” &&
  “ (selected_edges_match_state g (0 : Int) s l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s l_lowcost l_edge_parent_2 1000000000) ” &&
  “ (((state_vertex_count (s)) < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent_2 1000000000)) ” &&
  “ (min_vertex_in_range g s (j + 1) 1000000000 minIndex l_lowcost l_edge_parent_2) ” &&
  “ ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < (j + 1)))) ”
  &&  emp
)

theorem proof_of_prim_adjacency_matrix_entail_wit_8_6_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_goal.prim_adjacency_matrix_entail_wit_8_6_boot := by
  change canonical_prim_adjacency_matrix_entail_wit_8_6_boot
  unfold canonical_prim_adjacency_matrix_entail_wit_8_6_boot
  right
  intro g src X n l_visited l_lowcost l_edge_parent s j i min minIndex H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29
  intro heap hh
  have hn:=min_vertex_in_range_skip_not_better_from_value g s j 1000000000 min minIndex l_lowcost l_edge_parent (by omega) H26 H1 H27 H28
  have hsp:
    TT && emp
    |-- emp := by
    try simp only[H8,H20]
    exact fun _ h=>h.2
  have hp0 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : ((j + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((s))) (Prim2_loop (g) (((state_vertex_count (s)) - 1))) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : (growing_subgraph_state g (s)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : (visited_matches_state g (s) l_visited) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : ((state_vertex_count ((s))) = (state_vertex_count (s))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : (selected_edges_match_state g (0 : Int) (s) (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : (lowcost_parent_match g (s) l_lowcost (l_edge_parent) 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp8 : (lowcost_sum_matches_state (s) l_lowcost) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp9 : (((state_vertex_count (s)) < n) -> (candidate_vertex_exists_in_range n g (s) l_lowcost (l_edge_parent) 1000000000)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp10 : (min_vertex_in_range g (s) (j + 1) 1000000000 minIndex l_lowcost (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp11 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < (j + 1)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(l_edge_parent),(s), ?_⟩
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor

private noncomputable def canonical_prim_adjacency_matrix_entail_wit_9_1_boot : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < n)) (PreH6 : (src = (0 : Int))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (prim_input_weight_bound n 1000000000)) (PreH10 : (PrimEnv g src)) (PreH11 : (INT_MIN <= min)) (PreH12 : (min <= INT_MAX)) (PreH13 : (i = (0 : Int))) (PreH14 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) (PreH15 : ((j = (0 : Int)) -> ((min = 1000000000) ∧ (minIndex = (-1))))) (PreH16 : ((1 <= j) -> ((min = (0 : Int)) ∧ (minIndex = (0 : Int))))) (PreH17 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) (PreH18 : (l_lowcost = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH19 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH20 : (l_edge_parent = (default_edge_list (n)))) (PreH21 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) ,
  ((( &( "j" ) )) # Int |-> (j))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
|--
  EX l_visited_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_2 : St,
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (i = (0 : Int)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ” &&
  “ (min = (0 : Int)) ” &&
  “ (minIndex = (0 : Int)) ” &&
  “ (l_lowcost_2 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ (l_edge_parent_2 = (default_edge_list (n))) ” &&
  “ (l_visited_2 = ((@repeat_Z Int) ((0 : Int)) (n))) ”
  &&  ((( &( "j" ) )) # Int |-> (n))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited_2)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
) ∨
(
forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < n)) (PreH6 : (src = (0 : Int))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (prim_input_weight_bound n 1000000000)) (PreH10 : (PrimEnv g src)) (PreH11 : (INT_MIN <= min)) (PreH12 : (min <= INT_MAX)) (PreH13 : (i = (0 : Int))) (PreH14 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) (PreH15 : ((j = (0 : Int)) -> ((min = 1000000000) ∧ (minIndex = (-1))))) (PreH16 : ((1 <= j) -> ((min = (0 : Int)) ∧ (minIndex = (0 : Int))))) (PreH17 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) (PreH18 : (l_lowcost = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH19 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH20 : (l_edge_parent = (default_edge_list (n)))) (PreH21 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) ,
  TT && emp 
|--
  EX s_2 : St,
  “ (j = n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (min = (0 : Int)) ” &&
  “ (minIndex = (0 : Int)) ” &&
  “ (lowcost_values_in_range 1000000000 ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ”
  &&  emp
)

theorem proof_of_prim_adjacency_matrix_entail_wit_9_1_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_goal.prim_adjacency_matrix_entail_wit_9_1_boot := by
  change canonical_prim_adjacency_matrix_entail_wit_9_1_boot
  unfold canonical_prim_adjacency_matrix_entail_wit_9_1_boot
  right
  intro g src X n l_visited l_lowcost l_edge_parent s j i min minIndex H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  intro heap hh
  have hj:j=n:=by omega
  have hmin:=H16 (by omega)
  have hsp:
    TT && emp
    |-- emp := by
    try simp only[H6,H13,H18,H20,H21,hj]
    exact fun _ h=>h.2
  have hp0 : (j = n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H6,H13,H18,H20,H21,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : ((0 : Int) <= minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H6,H13,H18,H20,H21,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : (minIndex < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H6,H13,H18,H20,H21,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : (min = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H6,H13,H18,H20,H21,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : (minIndex = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H6,H13,H18,H20,H21,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : (lowcost_values_in_range 1000000000 ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H6,H13,H18,H20,H21,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(s), ?_⟩
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor

private noncomputable def canonical_prim_adjacency_matrix_entail_wit_9_2_boot : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < n)) (PreH6 : (src = (0 : Int))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (prim_input_weight_bound n 1000000000)) (PreH10 : (PrimEnv g src)) (PreH11 : (INT_MIN <= min)) (PreH12 : (min <= INT_MAX)) (PreH13 : (1 <= i)) (PreH14 : (i < n)) (PreH15 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1))) X)) (PreH16 : (growing_subgraph_state g s)) (PreH17 : (visited_matches_state g s l_visited)) (PreH18 : ((state_vertex_count (s)) = i)) (PreH19 : (selected_edges_match_state g src s l_edge_parent)) (PreH20 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH21 : (lowcost_sum_matches_state s l_lowcost)) (PreH22 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH23 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000))) (PreH24 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent)) (PreH25 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH26 : ((minIndex ≠ (-1)) -> (min = ((@Znth Int) (minIndex) (l_lowcost) ((0 : Int)))))) (PreH27 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) ,
  ((( &( "j" ) )) # Int |-> (j))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
|--
  EX l_visited_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_2 : St, EX u : Int, EX v : Int,
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_2)) (Prim2_loop (g) ((i - 1))) X) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited_2) ” &&
  “ ((state_vertex_count (s_2)) = i) ” &&
  “ (selected_edges_match_state g src s_2 l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost_2 l_edge_parent_2 1000000000) ” &&
  “ (lowcost_sum_matches_state s_2 l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ (candidate_vertex_exists_in_range n g s_2 l_lowcost_2 l_edge_parent_2 1000000000) ” &&
  “ (minIndex ≠ (-1)) ” &&
  “ (min = ((@Znth Int) (minIndex) (l_lowcost_2) ((0 : Int)))) ” &&
  “ (selected_parent_edge_is_min_cut_edge g s_2 l_edge_parent_2 minIndex) ” &&
  “ (selected_parent_pair g s_2 l_edge_parent_2 minIndex u v) ” &&
  “ (min_vertex_in_range g s_2 n 1000000000 minIndex l_lowcost_2 l_edge_parent_2) ”
  &&  ((( &( "j" ) )) # Int |-> (n))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited_2)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
) ∨
(
forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_edge_parent : (List E)) (s : St) (j : Int) (i : Int) (min : Int) (minIndex : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < n)) (PreH6 : (src = (0 : Int))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (prim_input_weight_bound n 1000000000)) (PreH10 : (PrimEnv g src)) (PreH11 : (INT_MIN <= min)) (PreH12 : (min <= INT_MAX)) (PreH13 : (1 <= i)) (PreH14 : (i < n)) (PreH15 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1))) X)) (PreH16 : (growing_subgraph_state g s)) (PreH17 : (visited_matches_state g s l_visited)) (PreH18 : ((state_vertex_count (s)) = i)) (PreH19 : (selected_edges_match_state g src s l_edge_parent)) (PreH20 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH21 : (lowcost_sum_matches_state s l_lowcost)) (PreH22 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH23 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000))) (PreH24 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent)) (PreH25 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH26 : ((minIndex ≠ (-1)) -> (min = ((@Znth Int) (minIndex) (l_lowcost) ((0 : Int)))))) (PreH27 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < j)))) ,
  TT && emp 
|--
  EX l_edge_parent_2 : (List E), EX s_2 : St, EX u : Int, EX v : Int,
  “ (j = n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) (((state_vertex_count (s)) - 1))) X) ” &&
  “ (selected_edges_match_state g (0 : Int) s l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s l_lowcost l_edge_parent_2 1000000000) ” &&
  “ (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent_2 1000000000) ” &&
  “ (minIndex ≠ (-1)) ” &&
  “ (min = ((@Znth Int) (minIndex) (l_lowcost) ((0 : Int)))) ” &&
  “ (selected_parent_edge_is_min_cut_edge g s l_edge_parent_2 minIndex) ” &&
  “ (selected_parent_pair g s l_edge_parent_2 minIndex u v) ” &&
  “ (min_vertex_in_range g s n 1000000000 minIndex l_lowcost l_edge_parent_2) ”
  &&  emp
)

theorem proof_of_prim_adjacency_matrix_entail_wit_9_2_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_goal.prim_adjacency_matrix_entail_wit_9_2_boot := by
  change canonical_prim_adjacency_matrix_entail_wit_9_2_boot
  unfold canonical_prim_adjacency_matrix_entail_wit_9_2_boot
  left
  intro matrix g src X n graph l_visited l_lowcost l_edge_parent s j i min minIndex visited lowcost H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have hm_heap:
    ((( &( "j" ) )) # Int |-> (j))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
    |-- “ adjacency_matrix_model n matrix g 1000000000 ” := by
    unfold GraphMatrixPtr.store_graph
    entailer!
  have hlen_heap:
    ((( &( "j" ) )) # Int |-> (j))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
    |-- “ Zlength l_lowcost=n ” := by
    prop_apply (naive_C_Rules.IntArray.full_Zlength lowcost n l_lowcost)
    entailer!
  intro heap hh
  have hm:=hm_heap heap hh
  have hlen:=hlen_heap heap hh
  have hj:j=n:=by omega
  have hcan:=H23 (by omega)
  have hmin:min_vertex_in_range g s n 1000000000 minIndex l_lowcost l_edge_parent:=hj ▸ H24
  have hne:=min_vertex_in_range_not_minus_one n g s 1000000000 minIndex l_lowcost l_edge_parent hcan hmin
  have hselected:=min_vertex_parent_is_min_cut_edge n matrix g s l_lowcost l_edge_parent 1000000000 minIndex hm H20 hmin hne
  obtain ⟨chosen_u,hpair⟩:=min_vertex_parent_pair_exists n g s l_lowcost l_edge_parent 1000000000 minIndex hmin hne
  have hval:=H26 hne
  have hib:=H27 hne
  have hsp:
    ((( &( "j" ) )) # Int |-> (j))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
    |-- ((( &( "j" ) )) # Int |-> (n))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n (l_visited))
  ** (naive_C_Rules.IntArray.full lowcost n (l_lowcost)) := by
    try simp only[H6,H18,hj]
    cancel
  have hp0 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H6,H18,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H6,H18,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : ((0 : Int) <= minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H6,H18,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : (minIndex < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H6,H18,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : (src = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H6,H18,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : (2 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H6,H18,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : (n < INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H6,H18,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : (prim_input_weight_bound n 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H6,H18,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp8 : (PrimEnv g src) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H6,H18,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp9 : (INT_MIN <= min) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H6,H18,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp10 : (min <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H6,H18,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp11 : (1 <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H6,H18,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp12 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H6,H18,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp13 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((s))) (Prim2_loop (g) ((i - 1))) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H6,H18,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp14 : (growing_subgraph_state g (s)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H6,H18,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp15 : (visited_matches_state g (s) (l_visited)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H6,H18,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp16 : ((state_vertex_count ((s))) = i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H6,H18,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp17 : (selected_edges_match_state g src (s) (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H6,H18,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp18 : (lowcost_parent_match g (s) (l_lowcost) (l_edge_parent) 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H6,H18,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp19 : (lowcost_sum_matches_state (s) (l_lowcost)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H6,H18,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp20 : (lowcost_values_in_range 1000000000 (l_lowcost)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H6,H18,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp21 : (candidate_vertex_exists_in_range n g (s) (l_lowcost) (l_edge_parent) 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H6,H18,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp22 : (minIndex ≠ (-1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H6,H18,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp23 : (min = ((@Znth Int) (minIndex) ((l_lowcost)) ((0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H6,H18,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp24 : (selected_parent_edge_is_min_cut_edge g (s) (l_edge_parent) minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H6,H18,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp25 : (selected_parent_pair g (s) (l_edge_parent) minIndex (chosen_u) (minIndex)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H6,H18,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp26 : (min_vertex_in_range g (s) n 1000000000 minIndex (l_lowcost) (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H6,H18,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  exact ⟨(l_visited),(l_lowcost),(l_edge_parent),(s),(chosen_u),(minIndex),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hsp heap hh⟩

private noncomputable def canonical_prim_adjacency_matrix_entail_wit_10_1_boot : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_edge_parent : (List E)) (s : St) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : (minIndex < n)) (PreH2 : ((0 : Int) <= minIndex)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < n)) (PreH5 : ((0 : Int) <= minIndex)) (PreH6 : (minIndex < n)) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000)) (PreH11 : (PrimEnv g src)) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (i = (0 : Int))) (PreH15 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) (PreH16 : (min = (0 : Int))) (PreH17 : (minIndex = (0 : Int))) (PreH18 : (l_lowcost = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH19 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH20 : (l_edge_parent = (default_edge_list (n)))) (PreH21 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) ,
  (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
|--
  EX l_visited_2 : (List Int), EX l_lowcost0 : (List Int), EX l_edge_parent0 : (List E), EX s_2 : St, EX s_after : St, EX row_ptr : Int,
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (i = (0 : Int)) ” &&
  “ (minIndex = (0 : Int)) ” &&
  “ (min = (0 : Int)) ” &&
  “ (s_after = (initSt (g) (src))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) ((0 : Int))) X) ” &&
  “ (growing_subgraph_state g s_after) ” &&
  “ (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ ((state_vertex_count (s_after)) = 1) ” &&
  “ (lowcost_sum_matches_state s_after l_lowcost0) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost0) ” &&
  “ (l_lowcost0 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (l_edge_parent0 = (default_edge_list (n))) ” &&
  “ (l_visited_2 = ((@repeat_Z Int) ((0 : Int)) (n))) ”
  &&  (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.IntArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited_2)))
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost0)
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_edge_parent : (List E)) (s : St) (i : Int) (minIndex : Int) (min : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH2 : (minIndex < n)) (PreH3 : ((0 : Int) <= minIndex)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < n)) (PreH6 : ((0 : Int) <= minIndex)) (PreH7 : (minIndex < n)) (PreH8 : (src = (0 : Int))) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (i = (0 : Int))) (PreH16 : ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X)) (PreH17 : (min = (0 : Int))) (PreH18 : (minIndex = (0 : Int))) (PreH19 : (l_lowcost = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH20 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH21 : (l_edge_parent = (default_edge_list (n)))) (PreH22 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) ,
  (naive_C_Rules.IntArray.full row_ptr ((@Zlength Int) ((Znth minIndex matrix __default))) (Znth minIndex matrix __default))
  ** (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex row_ptr matrix)
|--
  EX s_2 : St,
  “ (l_lowcost = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (((@replace_Znth Int) (minIndex) (1) (l_visited)) = ((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (i = (0 : Int)) ” &&
  “ (minIndex = (0 : Int)) ” &&
  “ (min = (0 : Int)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((initSt (g) (src)))) (Prim2_loop (g) ((0 : Int))) X) ” &&
  “ (growing_subgraph_state g (initSt (g) (src))) ” &&
  “ (visited_matches_state g (initSt (g) (src)) ((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n))))) ” &&
  “ ((state_vertex_count ((initSt (g) (src)))) = 1) ” &&
  “ (lowcost_sum_matches_state (initSt (g) (src)) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (lowcost_values_in_range 1000000000 ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ”
  &&  (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (naive_C_Rules.IntArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
)

theorem proof_of_prim_adjacency_matrix_entail_wit_10_1_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_goal.prim_adjacency_matrix_entail_wit_10_1_boot := by
  change canonical_prim_adjacency_matrix_entail_wit_10_1_boot
  unfold canonical_prim_adjacency_matrix_entail_wit_10_1_boot
  right
  intro matrix g src X n graph l_visited l_lowcost l_edge_parent s i minIndex min row_ptr_2 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22
  intro heap hh
  have hm:adjacency_matrix_model n matrix g 1000000000:=H1
  have hrow:=hm.1.2 minIndex (by omega)
  have hcount:=initSt_state_vertex_count g src
  have hgrow:=initSt_growing_subgraph_state g src H12
  have hsafe:=initStPred_Prim2_to_loop0 g src X H16
  have hsum:=initSt_lowcost_sum_matches_state n g src 1000000000 H8 (by omega) H11
  have hlow:=init_lowcost_values_in_range n 1000000000 (by omega) (by omega)
  have hvis:=initSt_visited_matches_state_zero_repeat n matrix g 1000000000 src hm H8
  have hsp_core:
    (naive_C_Rules.IntArray.full row_ptr_2 ((@Zlength Int) ((Znth minIndex matrix __default))) (Znth minIndex matrix __default))
    |-- (naive_C_Rules.IntArray.full row_ptr_2 ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) := by
    rw[Znth_indep matrix minIndex __default [] (by rw[hm.1.1];omega)]
    cancel
  have hsp :
    (naive_C_Rules.IntArray.full row_ptr_2 ((@Zlength Int) ((Znth minIndex matrix __default))) (Znth minIndex matrix __default))
  ** (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex row_ptr_2 matrix)
    |-- (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex row_ptr_2 matrix)
  ** (naive_C_Rules.IntArray.full row_ptr_2 ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) := by
    sep_apply hsp_core
    entailer!
  have hp0 : (l_lowcost = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H15,H17,H18,H19,H21,H22] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : (((@replace_Znth Int) (minIndex) (1) (l_visited)) = ((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H15,H17,H18,H19,H21,H22] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H15,H17,H18,H19,H21,H22] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H15,H17,H18,H19,H21,H22] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : ((0 : Int) <= minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H15,H17,H18,H19,H21,H22] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : (minIndex < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H15,H17,H18,H19,H21,H22] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H15,H17,H18,H19,H21,H22] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H15,H17,H18,H19,H21,H22] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp8 : (src = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H15,H17,H18,H19,H21,H22] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp9 : (2 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H15,H17,H18,H19,H21,H22] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp10 : (n < INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H15,H17,H18,H19,H21,H22] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp11 : (prim_input_weight_bound n 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H15,H17,H18,H19,H21,H22] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp12 : (PrimEnv g src) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H15,H17,H18,H19,H21,H22] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp13 : (INT_MIN <= min) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H15,H17,H18,H19,H21,H22] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp14 : (min <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H15,H17,H18,H19,H21,H22] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp15 : (i = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H15,H17,H18,H19,H21,H22] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp16 : (minIndex = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H15,H17,H18,H19,H21,H22] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp17 : (min = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H15,H17,H18,H19,H21,H22] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((initSt (g) (src)))) (Prim2_loop (g) ((0 : Int))) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H15,H17,H18,H19,H21,H22] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp19 : (growing_subgraph_state g (initSt (g) (src))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H15,H17,H18,H19,H21,H22] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp20 : (visited_matches_state g (initSt (g) (src)) ((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H15,H17,H18,H19,H21,H22] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp21 : ((state_vertex_count ((initSt (g) (src)))) = 1) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H15,H17,H18,H19,H21,H22] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp22 : (lowcost_sum_matches_state (initSt (g) (src)) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H15,H17,H18,H19,H21,H22] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp23 : (lowcost_values_in_range 1000000000 ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H15,H17,H18,H19,H21,H22] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(s), ?_⟩
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor

private noncomputable def canonical_prim_adjacency_matrix_entail_wit_10_2_boot : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_edge_parent : (List E)) (s : St) (u : Int) (v : Int) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : (minIndex < n)) (PreH2 : ((0 : Int) <= minIndex)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < n)) (PreH5 : ((0 : Int) <= minIndex)) (PreH6 : (minIndex < n)) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000)) (PreH11 : (PrimEnv g src)) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (1 <= i)) (PreH15 : (i < n)) (PreH16 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1))) X)) (PreH17 : (growing_subgraph_state g s)) (PreH18 : (visited_matches_state g s l_visited)) (PreH19 : ((state_vertex_count (s)) = i)) (PreH20 : (selected_edges_match_state g src s l_edge_parent)) (PreH21 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH22 : (lowcost_sum_matches_state s l_lowcost)) (PreH23 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH24 : (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000)) (PreH25 : (minIndex ≠ (-1))) (PreH26 : (min = ((@Znth Int) (minIndex) (l_lowcost) ((0 : Int))))) (PreH27 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent minIndex)) (PreH28 : (selected_parent_pair g s l_edge_parent minIndex u v)) (PreH29 : (min_vertex_in_range g s n 1000000000 minIndex l_lowcost l_edge_parent)) ,
  (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
|--
  EX l_visited_2 : (List Int), EX l_lowcost0 : (List Int), EX l_edge_parent0 : (List E), EX s_2 : St, EX s_after : St, EX u_2 : Int, EX v_2 : Int, EX row_ptr : Int,
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int)))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited_2) ” &&
  “ ((state_vertex_count (s_2)) = i) ” &&
  “ (selected_edges_match_state g src s_2 l_edge_parent0) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost0 l_edge_parent0 1000000000) ” &&
  “ (lowcost_sum_matches_state s_2 l_lowcost0) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost0) ” &&
  “ (selected_parent_edge_is_min_cut_edge g s_2 l_edge_parent0 minIndex) ” &&
  “ (selected_parent_pair g s_2 l_edge_parent0 minIndex u_2 v_2) ” &&
  “ (selected_parent_add_to_mst g s_2 s_after l_edge_parent0 minIndex) ” &&
  “ (growing_subgraph_state g s_after) ” &&
  “ (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ ((state_vertex_count (s_after)) = (i + 1)) ” &&
  “ (selected_edges_match_state g src s_after l_edge_parent0) ” &&
  “ (lowcost_sum_matches_state s_after l_lowcost0) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost0) ”
  &&  (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.IntArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited_2)))
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost0)
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_edge_parent : (List E)) (s : St) (u : Int) (v : Int) (i : Int) (minIndex : Int) (min : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH2 : (minIndex < n)) (PreH3 : ((0 : Int) <= minIndex)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < n)) (PreH6 : ((0 : Int) <= minIndex)) (PreH7 : (minIndex < n)) (PreH8 : (src = (0 : Int))) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000)) (PreH12 : (PrimEnv g src)) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i < n)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1))) X)) (PreH18 : (growing_subgraph_state g s)) (PreH19 : (visited_matches_state g s l_visited)) (PreH20 : ((state_vertex_count (s)) = i)) (PreH21 : (selected_edges_match_state g src s l_edge_parent)) (PreH22 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH23 : (lowcost_sum_matches_state s l_lowcost)) (PreH24 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH25 : (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000)) (PreH26 : (minIndex ≠ (-1))) (PreH27 : (min = ((@Znth Int) (minIndex) (l_lowcost) ((0 : Int))))) (PreH28 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent minIndex)) (PreH29 : (selected_parent_pair g s l_edge_parent minIndex u v)) (PreH30 : (min_vertex_in_range g s n 1000000000 minIndex l_lowcost l_edge_parent)) ,
  (naive_C_Rules.IntArray.full row_ptr ((@Zlength Int) ((Znth minIndex matrix __default))) (Znth minIndex matrix __default))
  ** (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex row_ptr matrix)
|--
  EX l_visited_2 : (List Int), EX l_edge_parent0 : (List E), EX s_2 : St, EX s_after : St, EX u_2 : Int, EX v_2 : Int,
  “ (((@replace_Znth Int) (minIndex) (1) (l_visited)) = ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ (min = ((@Znth Int) (minIndex) (l_lowcost) ((0 : Int)))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited_2) ” &&
  “ ((state_vertex_count (s_2)) = i) ” &&
  “ (selected_edges_match_state g src s_2 l_edge_parent0) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost l_edge_parent0 1000000000) ” &&
  “ (lowcost_sum_matches_state s_2 l_lowcost) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost) ” &&
  “ (selected_parent_edge_is_min_cut_edge g s_2 l_edge_parent0 minIndex) ” &&
  “ (selected_parent_pair g s_2 l_edge_parent0 minIndex u_2 v_2) ” &&
  “ (selected_parent_add_to_mst g s_2 s_after l_edge_parent0 minIndex) ” &&
  “ (growing_subgraph_state g s_after) ” &&
  “ (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ ((state_vertex_count (s_after)) = (i + 1)) ” &&
  “ (selected_edges_match_state g src s_after l_edge_parent0) ” &&
  “ (lowcost_sum_matches_state s_after l_lowcost) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost) ”
  &&  (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (naive_C_Rules.IntArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
)

theorem proof_of_prim_adjacency_matrix_entail_wit_10_2_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_goal.prim_adjacency_matrix_entail_wit_10_2_boot := by
  change canonical_prim_adjacency_matrix_entail_wit_10_2_boot
  unfold canonical_prim_adjacency_matrix_entail_wit_10_2_boot
  left
  intro matrix g src X n graph l_visited l_lowcost l_edge_parent s u v i minIndex min visited lowcost H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have hm_heap:
    (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
    |-- “ adjacency_matrix_model n matrix g 1000000000 ” := by
    unfold GraphMatrixPtr.store_graph
    entailer!
  have hlen_heap:
    (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
    |-- “ Zlength l_lowcost=n ” := by
    prop_apply (naive_C_Rules.IntArray.full_Zlength lowcost n l_lowcost)
    entailer!
  have hvl_heap:
    (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
    |-- “ Zlength (replace_Znth minIndex 1 l_visited)=n ” := by
    prop_apply (naive_C_Rules.IntArray.full_Zlength visited n (replace_Znth minIndex 1 l_visited))
    entailer!
  intro heap hh
  have hm:=hm_heap heap hh
  have hlen:=hlen_heap heap hh
  have hvl:=hvl_heap heap hh
  obtain ⟨next,hadd⟩:=selected_parent_add_to_mst_exists g src s l_edge_parent minIndex u v H11 H17 H28
  have hrow:=hm.1.2 minIndex (by omega)
  have hgrow:=selected_parent_add_to_mst_growing g s next l_edge_parent minIndex H17 hadd
  have hcount:=selected_parent_add_to_mst_state_vertex_count g s next l_edge_parent minIndex H17 hadd
  have hcounti:state_vertex_count next=i+1:=by omega
  have hsafe:=selected_parent_prim2_loop_step n matrix g 1000000000 i X s next l_edge_parent minIndex H11.1 hm H14 H15 H16 H27 hadd
  have hvis:=selected_parent_add_to_mst_visited_matches_replaced_len n matrix g 1000000000 s next l_edge_parent minIndex l_visited hm hvl hadd H18
  have hparent:=selected_parent_add_to_mst_parent_edges_match g src s next l_edge_parent minIndex H17 H20 hadd
  have hsum:=selected_parent_add_to_mst_lowcost_sum_matches_state g s next l_lowcost l_edge_parent 1000000000 minIndex (H7 ▸ H11) H17 H21 H22 hadd
  have hsplit:
    (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
    |-- EX row_ptr : Int, (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex (row_ptr) matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> ((row_ptr)))
  ** (naive_C_Rules.IntArray.full (row_ptr) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) ((l_visited))))
  ** (naive_C_Rules.IntArray.full lowcost n (l_lowcost)) := by
    unfold GraphMatrixPtr.store_graph
    Intros
    sep_apply (naive_C_Rules.IntPtrArray2.full_split_to_missing_i graph minIndex n matrix (by omega))
    Intros row_ptr
    Exists row_ptr
    entailer!
  obtain ⟨row_ptr,hspval⟩:=hsplit heap hh
  have hp0 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H19,H26] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H19,H26] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : ((0 : Int) <= minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H19,H26] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : (minIndex < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H19,H26] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H19,H26] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H19,H26] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : (src = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H19,H26] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : (2 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H19,H26] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp8 : (n < INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H19,H26] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp9 : (prim_input_weight_bound n 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H19,H26] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp10 : (PrimEnv g src) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H19,H26] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp11 : (INT_MIN <= min) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H19,H26] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp12 : (min <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H19,H26] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp13 : (1 <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H19,H26] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp14 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H19,H26] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp15 : (min = ((@Znth Int) (minIndex) ((l_lowcost)) ((0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H19,H26] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp16 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((next))) (Prim2_loop (g) (i)) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H19,H26] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp17 : (growing_subgraph_state g (s)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H19,H26] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp18 : (visited_matches_state g (s) (l_visited)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H19,H26] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp19 : ((state_vertex_count ((s))) = i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H19,H26] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp20 : (selected_edges_match_state g src (s) (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H19,H26] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp21 : (lowcost_parent_match g (s) (l_lowcost) (l_edge_parent) 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H19,H26] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp22 : (lowcost_sum_matches_state (s) (l_lowcost)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H19,H26] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp23 : (lowcost_values_in_range 1000000000 (l_lowcost)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H19,H26] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp24 : (selected_parent_edge_is_min_cut_edge g (s) (l_edge_parent) minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H19,H26] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp25 : (selected_parent_pair g (s) (l_edge_parent) minIndex (u) (v)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H19,H26] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp26 : (selected_parent_add_to_mst g (s) (next) (l_edge_parent) minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H19,H26] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp27 : (growing_subgraph_state g (next)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H19,H26] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp28 : (visited_matches_state g (next) ((@replace_Znth Int) (minIndex) (1) ((l_visited)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H19,H26] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp29 : ((state_vertex_count ((next))) = (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H19,H26] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp30 : (selected_edges_match_state g src (next) (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H19,H26] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp31 : (lowcost_sum_matches_state (next) (l_lowcost)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H19,H26] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp32 : (lowcost_values_in_range 1000000000 (l_lowcost)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H19,H26] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  exact ⟨(l_visited),(l_lowcost),(l_edge_parent),(s),(next),(u),(v),(row_ptr),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hp27,hp28,hp29,hp30,hp31,hp32,hspval⟩

private noncomputable def canonical_prim_adjacency_matrix_entail_wit_11_1_boot : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_edge_parent0 : (List E)) (s : St) (s_after : St) (row_ptr : Int) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n)) (PreH6 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000)) (PreH11 : (PrimEnv g src)) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (i = (0 : Int))) (PreH15 : (minIndex = (0 : Int))) (PreH16 : (min = (0 : Int))) (PreH17 : (s_after = (initSt (g) (src)))) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) ((0 : Int))) X)) (PreH19 : (growing_subgraph_state g s_after)) (PreH20 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH21 : ((state_vertex_count (s_after)) = 1)) (PreH22 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH23 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH24 : (l_lowcost0 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH25 : (l_edge_parent0 = (default_edge_list (n)))) (PreH26 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) ,
  (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.IntArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost0)
|--
  EX l_visited_2 : (List Int), EX l_lowcost0_2 : (List Int), EX l_lowcost : (List Int), EX l_edge_parent0_2 : (List E), EX l_edge_parent : (List E), EX s_2 : St, EX s_after_2 : St,
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (i = (0 : Int)) ” &&
  “ (minIndex = (0 : Int)) ” &&
  “ (min = (0 : Int)) ” &&
  “ (s_after_2 = (initSt (g) (src))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) ((0 : Int))) X) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ ((state_vertex_count (s_after_2)) = 1) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost0_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost0_2) ” &&
  “ (l_lowcost0_2 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (l_edge_parent0_2 = (default_edge_list (n))) ” &&
  “ (l_visited_2 = ((@repeat_Z Int) ((0 : Int)) (n))) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex (0 : Int) l_lowcost0_2 l_edge_parent0_2 l_lowcost l_edge_parent) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) ”
  &&  (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.IntArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited_2)))
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_edge_parent0 : (List E)) (s : St) (s_after : St) (i : Int) (minIndex : Int) (min : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n)) (PreH6 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000)) (PreH11 : (PrimEnv g src)) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (i = (0 : Int))) (PreH15 : (minIndex = (0 : Int))) (PreH16 : (min = (0 : Int))) (PreH17 : (s_after = (initSt (g) (src)))) (PreH18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) ((0 : Int))) X)) (PreH19 : (growing_subgraph_state g s_after)) (PreH20 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH21 : ((state_vertex_count (s_after)) = 1)) (PreH22 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH23 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH24 : (l_lowcost0 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH25 : (l_edge_parent0 = (default_edge_list (n)))) (PreH26 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) ,
  TT && emp 
|--
  EX l_edge_parent : (List E), EX s_2 : St,
  “ (((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (n)))) = ((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int)))))))))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int)))))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((initSt (g) ((0 : Int))))) (Prim2_loop (g) ((0 : Int))) X) ” &&
  “ (growing_subgraph_state g (initSt (g) ((0 : Int)))) ” &&
  “ (visited_matches_state g (initSt (g) ((0 : Int))) ((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int)))))))))) ” &&
  “ ((state_vertex_count ((initSt (g) ((0 : Int))))) = 1) ” &&
  “ (lowcost_sum_matches_state (initSt (g) ((0 : Int))) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int)))))))))) ” &&
  “ (lowcost_values_in_range 1000000000 ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int)))))))))) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 (initSt (g) ((0 : Int))) (0 : Int) (0 : Int) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int))))))))) (default_edge_list (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int))))))) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) l_edge_parent) ” &&
  “ (lowcost_sum_matches_state (initSt (g) ((0 : Int))) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int)))))) ”
  &&  emp
)

theorem proof_of_prim_adjacency_matrix_entail_wit_11_1_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_goal.prim_adjacency_matrix_entail_wit_11_1_boot := by
  change canonical_prim_adjacency_matrix_entail_wit_11_1_boot
  unfold canonical_prim_adjacency_matrix_entail_wit_11_1_boot
  right
  intro matrix g src X n l_visited l_lowcost0 l_edge_parent0 s s_after i minIndex min H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26
  intro heap hh
  have hm:adjacency_matrix_model n matrix g 1000000000:=H6
  have hrow0:Zlength (Znth 0 matrix [])=n:=by simpa only[H15] using H5
  have hcount:=initSt_state_vertex_count g 0
  have hscan:=scan_matrix_row_prefix_update_zero g matrix 1000000000 s_after minIndex l_lowcost0 l_edge_parent0
  have hsp:
    TT && emp
    |-- emp := by
    try simp only[H5,H7,H14,H15,H16,H17,H21,H24,H25,H26,hrow0]
    exact fun _ h=>h.2
  have hp0 : (((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (n)))) = ((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int)))))))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H7,H14,H15,H16,H17,H21,H24,H25,H26,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H7,H14,H15,H16,H17,H21,H24,H25,H26,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : ((0 : Int) <= ((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int)))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H7,H14,H15,H16,H17,H21,H24,H25,H26,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((initSt (g) ((0 : Int))))) (Prim2_loop (g) ((0 : Int))) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H7,H14,H15,H16,H17,H21,H24,H25,H26,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : (growing_subgraph_state g (initSt (g) ((0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H7,H14,H15,H16,H17,H21,H24,H25,H26,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : (visited_matches_state g (initSt (g) ((0 : Int))) ((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int)))))))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H7,H14,H15,H16,H17,H21,H24,H25,H26,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : ((state_vertex_count ((initSt (g) ((0 : Int))))) = 1) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H7,H14,H15,H16,H17,H21,H24,H25,H26,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : (lowcost_sum_matches_state (initSt (g) ((0 : Int))) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int)))))))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H7,H14,H15,H16,H17,H21,H24,H25,H26,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp8 : (lowcost_values_in_range 1000000000 ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int)))))))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H7,H14,H15,H16,H17,H21,H24,H25,H26,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp9 : (scan_matrix_row_prefix_update g matrix 1000000000 (initSt (g) ((0 : Int))) (0 : Int) (0 : Int) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int))))))))) (default_edge_list (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int))))))) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) (l_edge_parent0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H7,H14,H15,H16,H17,H21,H24,H25,H26,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp10 : (lowcost_sum_matches_state (initSt (g) ((0 : Int))) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H7,H14,H15,H16,H17,H21,H24,H25,H26,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp11 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H7,H14,H15,H16,H17,H21,H24,H25,H26,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp12 : ((0 : Int) <= ((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int)))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H7,H14,H15,H16,H17,H21,H24,H25,H26,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(l_edge_parent0),(s), ?_⟩
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor

private noncomputable def canonical_prim_adjacency_matrix_entail_wit_11_2_boot : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_edge_parent0 : (List E)) (s : St) (s_after : St) (u : Int) (v : Int) (row_ptr : Int) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n)) (PreH6 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000)) (PreH11 : (PrimEnv g src)) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (1 <= i)) (PreH15 : (i < n)) (PreH16 : (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int))))) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) (PreH18 : (growing_subgraph_state g s)) (PreH19 : (visited_matches_state g s l_visited)) (PreH20 : ((state_vertex_count (s)) = i)) (PreH21 : (selected_edges_match_state g src s l_edge_parent0)) (PreH22 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000)) (PreH23 : (lowcost_sum_matches_state s l_lowcost0)) (PreH24 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH25 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex)) (PreH26 : (selected_parent_pair g s l_edge_parent0 minIndex u v)) (PreH27 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex)) (PreH28 : (growing_subgraph_state g s_after)) (PreH29 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH30 : ((state_vertex_count (s_after)) = (i + 1))) (PreH31 : (selected_edges_match_state g src s_after l_edge_parent0)) (PreH32 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH33 : (lowcost_values_in_range 1000000000 l_lowcost0)) ,
  (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.IntArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost0)
|--
  EX l_visited_2 : (List Int), EX l_lowcost0_2 : (List Int), EX l_lowcost : (List Int), EX l_edge_parent0_2 : (List E), EX l_edge_parent : (List E), EX s_2 : St, EX s_after_2 : St, EX u_2 : Int, EX v_2 : Int,
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ (min = ((@Znth Int) (minIndex) (l_lowcost0_2) ((0 : Int)))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited_2) ” &&
  “ ((state_vertex_count (s_2)) = i) ” &&
  “ (selected_edges_match_state g src s_2 l_edge_parent0_2) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost0_2 l_edge_parent0_2 1000000000) ” &&
  “ (selected_parent_edge_is_min_cut_edge g s_2 l_edge_parent0_2 minIndex) ” &&
  “ (selected_parent_pair g s_2 l_edge_parent0_2 minIndex u_2 v_2) ” &&
  “ (selected_parent_add_to_mst g s_2 s_after_2 l_edge_parent0_2 minIndex) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ ((state_vertex_count (s_after_2)) = (i + 1)) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent0_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost0_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost0_2) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex (0 : Int) l_lowcost0_2 l_edge_parent0_2 l_lowcost l_edge_parent) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) ”
  &&  (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.IntArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited_2)))
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_edge_parent0 : (List E)) (s : St) (s_after : St) (u : Int) (v : Int) (i : Int) (minIndex : Int) (min : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n)) (PreH6 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000)) (PreH11 : (PrimEnv g src)) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (1 <= i)) (PreH15 : (i < n)) (PreH16 : (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int))))) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) (PreH18 : (growing_subgraph_state g s)) (PreH19 : (visited_matches_state g s l_visited)) (PreH20 : ((state_vertex_count (s)) = i)) (PreH21 : (selected_edges_match_state g src s l_edge_parent0)) (PreH22 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000)) (PreH23 : (lowcost_sum_matches_state s l_lowcost0)) (PreH24 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH25 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex)) (PreH26 : (selected_parent_pair g s l_edge_parent0 minIndex u v)) (PreH27 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex)) (PreH28 : (growing_subgraph_state g s_after)) (PreH29 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH30 : ((state_vertex_count (s_after)) = (i + 1))) (PreH31 : (selected_edges_match_state g src s_after l_edge_parent0)) (PreH32 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH33 : (lowcost_values_in_range 1000000000 l_lowcost0)) ,
  TT && emp 
|--
  EX l_edge_parent0_2 : (List E), EX l_edge_parent : (List E), EX s_2 : St, EX s_after_2 : St, EX u_2 : Int, EX v_2 : Int,
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) ((state_vertex_count (s)))) X) ” &&
  “ (selected_edges_match_state g (0 : Int) s l_edge_parent0_2) ” &&
  “ (lowcost_parent_match g s l_lowcost0 l_edge_parent0_2 1000000000) ” &&
  “ (selected_parent_edge_is_min_cut_edge g s l_edge_parent0_2 minIndex) ” &&
  “ (selected_parent_pair g s l_edge_parent0_2 minIndex u_2 v_2) ” &&
  “ (selected_parent_add_to_mst g s s_after_2 l_edge_parent0_2 minIndex) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) (minIndex) (1) (l_visited))) ” &&
  “ ((state_vertex_count (s_after_2)) = ((state_vertex_count (s)) + 1)) ” &&
  “ (selected_edges_match_state g (0 : Int) s_after_2 l_edge_parent0_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost0) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex (0 : Int) l_lowcost0 l_edge_parent0_2 l_lowcost0 l_edge_parent) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost0) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) ”
  &&  emp
)

theorem proof_of_prim_adjacency_matrix_entail_wit_11_2_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_goal.prim_adjacency_matrix_entail_wit_11_2_boot := by
  change canonical_prim_adjacency_matrix_entail_wit_11_2_boot
  unfold canonical_prim_adjacency_matrix_entail_wit_11_2_boot
  right
  intro matrix g src X n l_visited l_lowcost0 l_edge_parent0 s s_after u v i minIndex min H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33
  intro heap hh
  have hm:adjacency_matrix_model n matrix g 1000000000:=H6
  have hscan:=scan_matrix_row_prefix_update_zero g matrix 1000000000 s_after minIndex l_lowcost0 l_edge_parent0
  have hsp:
    TT && emp
    |-- emp := by
    try simp only[H5,H7,H16,H20,H30]
    exact fun _ h=>h.2
  have hp0 : (((@replace_Znth Int) (minIndex) (1) (l_visited)) = ((@replace_Znth Int) (minIndex) (1) ((l_visited)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H7,H16,H20,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H7,H16,H20,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : ((0 : Int) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H7,H16,H20,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : (((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int))) = ((@Znth Int) (minIndex) ((l_lowcost0)) ((0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H7,H16,H20,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((s_after))) (Prim2_loop (g) ((state_vertex_count (s)))) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H7,H16,H20,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : (growing_subgraph_state g (s)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H7,H16,H20,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : (visited_matches_state g (s) (l_visited)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H7,H16,H20,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : ((state_vertex_count ((s))) = (state_vertex_count (s))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H7,H16,H20,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp8 : (selected_edges_match_state g (0 : Int) (s) (l_edge_parent0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H7,H16,H20,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp9 : (lowcost_parent_match g (s) (l_lowcost0) (l_edge_parent0) 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H7,H16,H20,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp10 : (selected_parent_edge_is_min_cut_edge g (s) (l_edge_parent0) minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H7,H16,H20,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp11 : (selected_parent_pair g (s) (l_edge_parent0) minIndex (u) (v)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H7,H16,H20,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp12 : (selected_parent_add_to_mst g (s) (s_after) (l_edge_parent0) minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H7,H16,H20,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp13 : (growing_subgraph_state g (s_after)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H7,H16,H20,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp14 : (visited_matches_state g (s_after) ((@replace_Znth Int) (minIndex) (1) ((l_visited)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H7,H16,H20,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp15 : ((state_vertex_count ((s_after))) = ((state_vertex_count (s)) + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H7,H16,H20,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp16 : (selected_edges_match_state g (0 : Int) (s_after) (l_edge_parent0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H7,H16,H20,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp17 : (lowcost_sum_matches_state (s_after) (l_lowcost0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H7,H16,H20,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp18 : (lowcost_values_in_range 1000000000 (l_lowcost0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H7,H16,H20,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp19 : (scan_matrix_row_prefix_update g matrix 1000000000 (s_after) minIndex (0 : Int) (l_lowcost0) (l_edge_parent0) l_lowcost0 (l_edge_parent0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H7,H16,H20,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp20 : (lowcost_sum_matches_state (s_after) l_lowcost0) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H7,H16,H20,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp21 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H7,H16,H20,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp22 : ((0 : Int) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H7,H16,H20,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(l_edge_parent0),(l_edge_parent0),(s),(s_after),(u),(v), ?_⟩
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor

private noncomputable def canonical_prim_adjacency_matrix_entail_wit_12_1_boot : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (row_ptr : Int) (j : Int) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : ((Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int)) ≠ 1000000000)) (PreH2 : (j < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH11 : (src = (0 : Int))) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (prim_input_weight_bound n 1000000000)) (PreH15 : (PrimEnv g src)) (PreH16 : (INT_MIN <= min)) (PreH17 : (min <= INT_MAX)) (PreH18 : (i = (0 : Int))) (PreH19 : (minIndex = (0 : Int))) (PreH20 : (min = (0 : Int))) (PreH21 : (s_after = (initSt (g) (src)))) (PreH22 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) ((0 : Int))) X)) (PreH23 : (growing_subgraph_state g s_after)) (PreH24 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH25 : ((state_vertex_count (s_after)) = 1)) (PreH26 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH27 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH28 : (l_lowcost0 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH29 : (l_edge_parent0 = (default_edge_list (n)))) (PreH30 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) (PreH31 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH32 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH33 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH34 : ((0 : Int) <= j)) (PreH35 : (j <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))))) ,
  (naive_C_Rules.IntArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
|--
  EX l_visited_2 : (List Int), EX l_lowcost0_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_edge_parent0_2 : (List E), EX l_edge_parent_2 : (List E), EX s_2 : St, EX s_after_2 : St,
  “ ((Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int)) = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))) ” &&
  “ ((Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int)) ≠ 1000000000) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (i = (0 : Int)) ” &&
  “ (minIndex = (0 : Int)) ” &&
  “ (min = (0 : Int)) ” &&
  “ (s_after_2 = (initSt (g) (src))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) ((0 : Int))) X) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ ((state_vertex_count (s_after_2)) = 1) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost0_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost0_2) ” &&
  “ (l_lowcost0_2 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (l_edge_parent0_2 = (default_edge_list (n))) ” &&
  “ (l_visited_2 = ((@repeat_Z Int) ((0 : Int)) (n))) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex j l_lowcost0_2 l_edge_parent0_2 l_lowcost_2 l_edge_parent_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ”
  &&  (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.IntArray.missing_i row_ptr j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((row_ptr + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited_2)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i lowcost j (0 : Int) n l_lowcost_2)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_lowcost_2) ((0 : Int)))))
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (row_ptr : Int) (j : Int) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : ((Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int)) ≠ 1000000000)) (PreH2 : (j < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH11 : (src = (0 : Int))) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (prim_input_weight_bound n 1000000000)) (PreH15 : (PrimEnv g src)) (PreH16 : (INT_MIN <= min)) (PreH17 : (min <= INT_MAX)) (PreH18 : (i = (0 : Int))) (PreH19 : (minIndex = (0 : Int))) (PreH20 : (min = (0 : Int))) (PreH21 : (s_after = (initSt (g) (src)))) (PreH22 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) ((0 : Int))) X)) (PreH23 : (growing_subgraph_state g s_after)) (PreH24 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH25 : ((state_vertex_count (s_after)) = 1)) (PreH26 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH27 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH28 : (l_lowcost0 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH29 : (l_edge_parent0 = (default_edge_list (n)))) (PreH30 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) (PreH31 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH32 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH33 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH34 : ((0 : Int) <= j)) (PreH35 : (j <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))))) ,
  (naive_C_Rules.IntArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (naive_C_Rules.IntArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex row_ptr matrix)
|--
  EX l_lowcost_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_2 : St,
  “ (((@Znth Int) (j) (l_lowcost_2) ((0 : Int))) = (Znth j l_lowcost (0 : Int))) ” &&
  “ (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n))))) ((0 : Int))) = (Znth j ((@replace_Znth Int) (minIndex) (1) (l_visited)) (0 : Int))) ” &&
  “ (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))) = (Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int))) ” &&
  “ ((Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int)) = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))) ” &&
  “ ((Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int)) ≠ 1000000000) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (i = (0 : Int)) ” &&
  “ (minIndex = (0 : Int)) ” &&
  “ (min = (0 : Int)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((initSt (g) (src)))) (Prim2_loop (g) ((0 : Int))) X) ” &&
  “ (growing_subgraph_state g (initSt (g) (src))) ” &&
  “ (visited_matches_state g (initSt (g) (src)) ((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n))))) ” &&
  “ ((state_vertex_count ((initSt (g) (src)))) = 1) ” &&
  “ (lowcost_sum_matches_state (initSt (g) (src)) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (lowcost_values_in_range 1000000000 ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 (initSt (g) (src)) minIndex j ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) (default_edge_list (n)) l_lowcost_2 l_edge_parent_2) ” &&
  “ (lowcost_sum_matches_state (initSt (g) (src)) l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ”
  &&  (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (naive_C_Rules.IntArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n)))))
  ** (naive_C_Rules.IntArray.missing_i lowcost j (0 : Int) n l_lowcost_2)
)

theorem proof_of_prim_adjacency_matrix_entail_wit_12_1_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_goal.prim_adjacency_matrix_entail_wit_12_1_boot := by
  change canonical_prim_adjacency_matrix_entail_wit_12_1_boot
  unfold canonical_prim_adjacency_matrix_entail_wit_12_1_boot
  right
  intro matrix g src X n graph l_visited l_lowcost0 l_lowcost l_edge_parent0 l_edge_parent s s_after row_ptr j i minIndex min visited lowcost H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35
  intro heap hh
  have hm:adjacency_matrix_model n matrix g 1000000000:=H10
  have hsp_core:
    (naive_C_Rules.IntArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (naive_C_Rules.IntArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
    |-- (naive_C_Rules.IntArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n)))))
  ** (naive_C_Rules.IntArray.missing_i lowcost j (0 : Int) n (l_lowcost)) := by
    try simp only[H9,H11,H18,H19,H20,H21,H25,H28,H29,H30]
    cancel
  have hsp :
    (naive_C_Rules.IntArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (naive_C_Rules.IntArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex row_ptr matrix)
    |-- (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (naive_C_Rules.IntArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n)))))
  ** (naive_C_Rules.IntArray.missing_i lowcost j (0 : Int) n (l_lowcost)) := by
    sep_apply hsp_core
    entailer!
  have hp0 : (((@Znth Int) (j) ((l_lowcost)) ((0 : Int))) = (Znth j l_lowcost (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H18,H19,H20,H21,H25,H28,H29,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n))))) ((0 : Int))) = (Znth j ((@replace_Znth Int) (minIndex) (1) (l_visited)) (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H18,H19,H20,H21,H25,H28,H29,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))) = (Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H18,H19,H20,H21,H25,H28,H29,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : ((Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int)) = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H18,H19,H20,H21,H25,H28,H29,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : ((Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int)) ≠ 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H18,H19,H20,H21,H25,H28,H29,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : ((0 : Int) <= j) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H18,H19,H20,H21,H25,H28,H29,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : (j < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H18,H19,H20,H21,H25,H28,H29,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H18,H19,H20,H21,H25,H28,H29,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp8 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H18,H19,H20,H21,H25,H28,H29,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp9 : ((0 : Int) <= minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H18,H19,H20,H21,H25,H28,H29,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp10 : (minIndex < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H18,H19,H20,H21,H25,H28,H29,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp11 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H18,H19,H20,H21,H25,H28,H29,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp12 : (src = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H18,H19,H20,H21,H25,H28,H29,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp13 : (2 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H18,H19,H20,H21,H25,H28,H29,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp14 : (n < INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H18,H19,H20,H21,H25,H28,H29,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp15 : (prim_input_weight_bound n 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H18,H19,H20,H21,H25,H28,H29,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp16 : (PrimEnv g src) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H18,H19,H20,H21,H25,H28,H29,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp17 : (i = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H18,H19,H20,H21,H25,H28,H29,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp18 : (minIndex = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H18,H19,H20,H21,H25,H28,H29,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp19 : (min = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H18,H19,H20,H21,H25,H28,H29,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp20 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((initSt (g) (src)))) (Prim2_loop (g) ((0 : Int))) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H18,H19,H20,H21,H25,H28,H29,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp21 : (growing_subgraph_state g (initSt (g) (src))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H18,H19,H20,H21,H25,H28,H29,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp22 : (visited_matches_state g (initSt (g) (src)) ((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H18,H19,H20,H21,H25,H28,H29,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp23 : ((state_vertex_count ((initSt (g) (src)))) = 1) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H18,H19,H20,H21,H25,H28,H29,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp24 : (lowcost_sum_matches_state (initSt (g) (src)) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H18,H19,H20,H21,H25,H28,H29,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp25 : (lowcost_values_in_range 1000000000 ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H18,H19,H20,H21,H25,H28,H29,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp26 : (scan_matrix_row_prefix_update g matrix 1000000000 (initSt (g) (src)) minIndex j ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) (default_edge_list (n)) (l_lowcost) (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H18,H19,H20,H21,H25,H28,H29,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp27 : (lowcost_sum_matches_state (initSt (g) (src)) (l_lowcost)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H18,H19,H20,H21,H25,H28,H29,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp28 : (lowcost_values_in_range 1000000000 (l_lowcost)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H18,H19,H20,H21,H25,H28,H29,H30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(l_lowcost),(l_edge_parent),(s), ?_⟩
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor

private noncomputable def canonical_prim_adjacency_matrix_entail_wit_12_2_boot : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (u : Int) (v : Int) (row_ptr : Int) (j : Int) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : ((Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int)) ≠ 1000000000)) (PreH2 : (j < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH11 : (src = (0 : Int))) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (prim_input_weight_bound n 1000000000)) (PreH15 : (PrimEnv g src)) (PreH16 : (INT_MIN <= min)) (PreH17 : (min <= INT_MAX)) (PreH18 : (1 <= i)) (PreH19 : (i < n)) (PreH20 : (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int))))) (PreH21 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) (PreH22 : (growing_subgraph_state g s)) (PreH23 : (visited_matches_state g s l_visited)) (PreH24 : ((state_vertex_count (s)) = i)) (PreH25 : (selected_edges_match_state g src s l_edge_parent0)) (PreH26 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000)) (PreH27 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex)) (PreH28 : (selected_parent_pair g s l_edge_parent0 minIndex u v)) (PreH29 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex)) (PreH30 : (growing_subgraph_state g s_after)) (PreH31 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH32 : ((state_vertex_count (s_after)) = (i + 1))) (PreH33 : (selected_edges_match_state g src s_after l_edge_parent0)) (PreH34 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH35 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH36 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH37 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH38 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH39 : ((0 : Int) <= j)) (PreH40 : (j <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))))) ,
  (naive_C_Rules.IntArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
|--
  EX l_visited_2 : (List Int), EX l_lowcost0_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_edge_parent0_2 : (List E), EX l_edge_parent_2 : (List E), EX s_2 : St, EX s_after_2 : St, EX u_2 : Int, EX v_2 : Int,
  “ ((Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int)) = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))) ” &&
  “ ((Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int)) ≠ 1000000000) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ (min = ((@Znth Int) (minIndex) (l_lowcost0_2) ((0 : Int)))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited_2) ” &&
  “ ((state_vertex_count (s_2)) = i) ” &&
  “ (selected_edges_match_state g src s_2 l_edge_parent0_2) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost0_2 l_edge_parent0_2 1000000000) ” &&
  “ (selected_parent_edge_is_min_cut_edge g s_2 l_edge_parent0_2 minIndex) ” &&
  “ (selected_parent_pair g s_2 l_edge_parent0_2 minIndex u_2 v_2) ” &&
  “ (selected_parent_add_to_mst g s_2 s_after_2 l_edge_parent0_2 minIndex) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ ((state_vertex_count (s_after_2)) = (i + 1)) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent0_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost0_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost0_2) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex j l_lowcost0_2 l_edge_parent0_2 l_lowcost_2 l_edge_parent_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ”
  &&  (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.IntArray.missing_i row_ptr j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((row_ptr + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited_2)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i lowcost j (0 : Int) n l_lowcost_2)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_lowcost_2) ((0 : Int)))))
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (u : Int) (v : Int) (j : Int) (i : Int) (minIndex : Int) (min : Int) ,
forall (PreH1 : ((Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int)) ≠ 1000000000)) (PreH2 : (j < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH11 : (src = (0 : Int))) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (prim_input_weight_bound n 1000000000)) (PreH15 : (PrimEnv g src)) (PreH16 : (INT_MIN <= min)) (PreH17 : (min <= INT_MAX)) (PreH18 : (1 <= i)) (PreH19 : (i < n)) (PreH20 : (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int))))) (PreH21 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) (PreH22 : (growing_subgraph_state g s)) (PreH23 : (visited_matches_state g s l_visited)) (PreH24 : ((state_vertex_count (s)) = i)) (PreH25 : (selected_edges_match_state g src s l_edge_parent0)) (PreH26 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000)) (PreH27 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex)) (PreH28 : (selected_parent_pair g s l_edge_parent0 minIndex u v)) (PreH29 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex)) (PreH30 : (growing_subgraph_state g s_after)) (PreH31 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH32 : ((state_vertex_count (s_after)) = (i + 1))) (PreH33 : (selected_edges_match_state g src s_after l_edge_parent0)) (PreH34 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH35 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH36 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH37 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH38 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH39 : ((0 : Int) <= j)) (PreH40 : (j <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))))) ,
  TT && emp 
|--
  EX l_edge_parent0_2 : (List E), EX l_edge_parent_2 : (List E), EX s_2 : St, EX s_after_2 : St, EX u_2 : Int, EX v_2 : Int,
  “ (((@Znth Int) (j) (l_lowcost) ((0 : Int))) = (Znth j l_lowcost (0 : Int))) ” &&
  “ (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) = (Znth j ((@replace_Znth Int) (minIndex) (1) (l_visited)) (0 : Int))) ” &&
  “ (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))) = (Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int))) ” &&
  “ ((Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int)) = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) ((state_vertex_count (s)))) X) ” &&
  “ (selected_edges_match_state g (0 : Int) s l_edge_parent0_2) ” &&
  “ (lowcost_parent_match g s l_lowcost0 l_edge_parent0_2 1000000000) ” &&
  “ (selected_parent_edge_is_min_cut_edge g s l_edge_parent0_2 minIndex) ” &&
  “ (selected_parent_pair g s l_edge_parent0_2 minIndex u_2 v_2) ” &&
  “ (selected_parent_add_to_mst g s s_after_2 l_edge_parent0_2 minIndex) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) (minIndex) (1) (l_visited))) ” &&
  “ ((state_vertex_count (s_after_2)) = ((state_vertex_count (s)) + 1)) ” &&
  “ (selected_edges_match_state g (0 : Int) s_after_2 l_edge_parent0_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost0) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex j l_lowcost0 l_edge_parent0_2 l_lowcost l_edge_parent_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost) ”
  &&  emp
)

theorem proof_of_prim_adjacency_matrix_entail_wit_12_2_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_goal.prim_adjacency_matrix_entail_wit_12_2_boot := by
  change canonical_prim_adjacency_matrix_entail_wit_12_2_boot
  unfold canonical_prim_adjacency_matrix_entail_wit_12_2_boot
  right
  intro matrix g src X n l_visited l_lowcost0 l_lowcost l_edge_parent0 l_edge_parent s s_after u v j i minIndex min H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40
  intro heap hh
  have hm:adjacency_matrix_model n matrix g 1000000000:=H10
  have hsp:
    TT && emp
    |-- emp := by
    try simp only[H9,H11,H20,H24,H32]
    exact fun _ h=>h.2
  have hp0 : (((@Znth Int) (j) (l_lowcost) ((0 : Int))) = (Znth j l_lowcost (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H20,H24,H32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) = (Znth j ((@replace_Znth Int) (minIndex) (1) (l_visited)) (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H20,H24,H32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))) = (Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H20,H24,H32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : ((Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int)) = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H20,H24,H32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : (((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int))) = ((@Znth Int) (minIndex) ((l_lowcost0)) ((0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H20,H24,H32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((s_after))) (Prim2_loop (g) ((state_vertex_count (s)))) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H20,H24,H32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : (growing_subgraph_state g (s)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H20,H24,H32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : (visited_matches_state g (s) l_visited) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H20,H24,H32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp8 : ((state_vertex_count ((s))) = (state_vertex_count (s))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H20,H24,H32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp9 : (selected_edges_match_state g (0 : Int) (s) (l_edge_parent0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H20,H24,H32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp10 : (lowcost_parent_match g (s) (l_lowcost0) (l_edge_parent0) 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H20,H24,H32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp11 : (selected_parent_edge_is_min_cut_edge g (s) (l_edge_parent0) minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H20,H24,H32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp12 : (selected_parent_pair g (s) (l_edge_parent0) minIndex (u) (v)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H20,H24,H32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp13 : (selected_parent_add_to_mst g (s) (s_after) (l_edge_parent0) minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H20,H24,H32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp14 : (growing_subgraph_state g (s_after)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H20,H24,H32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp15 : (visited_matches_state g (s_after) ((@replace_Znth Int) (minIndex) (1) (l_visited))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H20,H24,H32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp16 : ((state_vertex_count ((s_after))) = ((state_vertex_count (s)) + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H20,H24,H32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp17 : (selected_edges_match_state g (0 : Int) (s_after) (l_edge_parent0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H20,H24,H32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp18 : (lowcost_sum_matches_state (s_after) (l_lowcost0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H20,H24,H32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp19 : (lowcost_values_in_range 1000000000 (l_lowcost0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H20,H24,H32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp20 : (scan_matrix_row_prefix_update g matrix 1000000000 (s_after) minIndex j (l_lowcost0) (l_edge_parent0) l_lowcost (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H20,H24,H32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp21 : (lowcost_sum_matches_state (s_after) l_lowcost) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H20,H24,H32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(l_edge_parent0),(l_edge_parent),(s),(s_after),(u),(v), ?_⟩
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor

private noncomputable def canonical_prim_adjacency_matrix_entail_wit_13_1_boot : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (u : Int) (v : Int) (w : Int) (minIndex : Int) (j : Int) (i : Int) (min : Int) (selected_row : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : (w < ((@Znth Int) (j) (l_lowcost) ((0 : Int))))) (PreH2 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) = (0 : Int))) (PreH3 : (w = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))))) (PreH4 : (w ≠ 1000000000)) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j < n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= minIndex)) (PreH10 : (minIndex < n)) (PreH11 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH12 : (src = (0 : Int))) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000)) (PreH16 : (PrimEnv g src)) (PreH17 : (1 <= i)) (PreH18 : (i < n)) (PreH19 : (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int))))) (PreH20 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) (PreH21 : (growing_subgraph_state g s)) (PreH22 : (visited_matches_state g s l_visited)) (PreH23 : ((state_vertex_count (s)) = i)) (PreH24 : (selected_edges_match_state g src s l_edge_parent0)) (PreH25 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000)) (PreH26 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex)) (PreH27 : (selected_parent_pair g s l_edge_parent0 minIndex u v)) (PreH28 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex)) (PreH29 : (growing_subgraph_state g s_after)) (PreH30 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH31 : ((state_vertex_count (s_after)) = (i + 1))) (PreH32 : (selected_edges_match_state g src s_after l_edge_parent0)) (PreH33 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH34 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH35 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH36 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH37 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (selected_row))
  ** (naive_C_Rules.IntArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (w))
|--
  EX l_visited_2 : (List Int), EX l_lowcost0_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_edge_parent0_2 : (List E), EX l_edge_parent_2 : (List E), EX s_2 : St, EX s_after_2 : St, EX u_2 : Int, EX v_2 : Int,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ (min = ((@Znth Int) (minIndex) (l_lowcost0_2) ((0 : Int)))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited_2) ” &&
  “ ((state_vertex_count (s_2)) = i) ” &&
  “ (selected_edges_match_state g src s_2 l_edge_parent0_2) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost0_2 l_edge_parent0_2 1000000000) ” &&
  “ (selected_parent_edge_is_min_cut_edge g s_2 l_edge_parent0_2 minIndex) ” &&
  “ (selected_parent_pair g s_2 l_edge_parent0_2 minIndex u_2 v_2) ” &&
  “ (selected_parent_add_to_mst g s_2 s_after_2 l_edge_parent0_2 minIndex) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ ((state_vertex_count (s_after_2)) = (i + 1)) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent0_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost0_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost0_2) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex (j + 1) l_lowcost0_2 l_edge_parent0_2 l_lowcost_2 l_edge_parent_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) ”
  &&  (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (selected_row))
  ** (naive_C_Rules.IntArray.full selected_row ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited_2)))
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (u : Int) (v : Int) (w : Int) (minIndex : Int) (j : Int) (i : Int) (min : Int) (selected_row : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : (w <= INT_MAX)) (PreH2 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) <= INT_MAX)) (PreH3 : (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))) <= INT_MAX)) (PreH4 : (w >= INT_MIN)) (PreH5 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) >= INT_MIN)) (PreH6 : (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))) >= INT_MIN)) (PreH7 : (w < ((@Znth Int) (j) (l_lowcost) ((0 : Int))))) (PreH8 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) = (0 : Int))) (PreH9 : (w = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))))) (PreH10 : (w ≠ 1000000000)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j < n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= minIndex)) (PreH16 : (minIndex < n)) (PreH17 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH18 : (src = (0 : Int))) (PreH19 : (2 <= n)) (PreH20 : (n < INT_MAX)) (PreH21 : (prim_input_weight_bound n 1000000000)) (PreH22 : (PrimEnv g src)) (PreH23 : (1 <= i)) (PreH24 : (i < n)) (PreH25 : (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int))))) (PreH26 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) (PreH27 : (growing_subgraph_state g s)) (PreH28 : (visited_matches_state g s l_visited)) (PreH29 : ((state_vertex_count (s)) = i)) (PreH30 : (selected_edges_match_state g src s l_edge_parent0)) (PreH31 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000)) (PreH32 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex)) (PreH33 : (selected_parent_pair g s l_edge_parent0 minIndex u v)) (PreH34 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex)) (PreH35 : (growing_subgraph_state g s_after)) (PreH36 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH37 : ((state_vertex_count (s_after)) = (i + 1))) (PreH38 : (selected_edges_match_state g src s_after l_edge_parent0)) (PreH39 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH40 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH41 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH42 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH43 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (naive_C_Rules.IntArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (w))
|--
  EX l_visited_2 : (List Int), EX l_lowcost0_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_edge_parent0_2 : (List E), EX l_edge_parent_2 : (List E), EX s_2 : St, EX s_after_2 : St, EX u_2 : Int, EX v_2 : Int,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ (min = ((@Znth Int) (minIndex) (l_lowcost0_2) ((0 : Int)))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited_2) ” &&
  “ ((state_vertex_count (s_2)) = i) ” &&
  “ (selected_edges_match_state g src s_2 l_edge_parent0_2) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost0_2 l_edge_parent0_2 1000000000) ” &&
  “ (selected_parent_edge_is_min_cut_edge g s_2 l_edge_parent0_2 minIndex) ” &&
  “ (selected_parent_pair g s_2 l_edge_parent0_2 minIndex u_2 v_2) ” &&
  “ (selected_parent_add_to_mst g s_2 s_after_2 l_edge_parent0_2 minIndex) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ ((state_vertex_count (s_after_2)) = (i + 1)) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent0_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost0_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost0_2) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex (j + 1) l_lowcost0_2 l_edge_parent0_2 l_lowcost_2 l_edge_parent_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) ”
  &&  (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (naive_C_Rules.IntArray.full selected_row ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited_2)))
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
)

theorem proof_of_prim_adjacency_matrix_entail_wit_13_1_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_goal.prim_adjacency_matrix_entail_wit_13_1_boot := by
  change canonical_prim_adjacency_matrix_entail_wit_13_1_boot
  unfold canonical_prim_adjacency_matrix_entail_wit_13_1_boot
  right
  intro matrix g src X n graph l_visited l_lowcost0 l_lowcost l_edge_parent0 l_edge_parent s s_after u v w minIndex j i min selected_row visited lowcost H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43
  have hcl_heap:
    (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (naive_C_Rules.IntArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (w))
    
    |-- “ Zlength l_lowcost=n ” := by
    prop_apply (naive_C_Rules.IntArray.missing_i_Zlength lowcost j 0 n l_lowcost)
    entailer!
  intro heap hh
  have hm:adjacency_matrix_model n matrix g 1000000000:=H17
  have hrow:=hm.1.2 minIndex (by omega)
  have hvj:=adjacency_matrix_vertex_in_graph n matrix g 1000000000 j hm (by omega)
  have hvmin:=adjacency_matrix_vertex_in_graph n matrix g 1000000000 minIndex hm (by omega)
  have hminlen:=H31.1 minIndex hvmin
  have hminval:=H40 minIndex hminlen.1
  have hcl:=hcl_heap heap hh
  have hjc:0≤j ∧ j<Zlength l_lowcost:=by rw[hcl];omega
  have hout:¬vvalid s_after.graph_in_state j:=by
    intro hv
    exact ((H36 j hvj).mpr hv) H8
  have hne:matrix_entry matrix minIndex j≠1000000000:=by simpa only[matrix_entry,←H9] using H10
  have hlt:matrix_entry matrix minIndex j<Znth j l_lowcost 0:=by simpa only[matrix_entry,←H9] using H7
  have hv:0≤matrix_entry matrix minIndex j ∧ matrix_entry matrix minIndex j≤1000000000:=by
    rcases hm.2.2.1 minIndex j (by omega) (by omega) with he|hb
    · exact False.elim (hne he)
    · exact ⟨hb.1,le_of_lt hb.2⟩
  have hstep:=scan_one_matrix_neighbor_update_take n g matrix 1000000000 s_after minIndex j l_lowcost l_edge_parent hm (by omega) (by omega) hout hne hlt
  have hsum:=lowcost_sum_matches_state_replace_outside g s_after l_lowcost j (matrix_entry matrix minIndex j) 1000000000 H35 hout hjc hv (by rw[hcl];exact H21) (fun v hv=>by rw[hcl];exact adjacency_matrix_vertex_bounds n matrix g 1000000000 v hm hv) H43 H42
  have hvalues:=lowcost_values_replace l_lowcost 1000000000 j (matrix_entry matrix minIndex j) hjc hv H43
  have hscan:=scan_matrix_row_prefix_update_snoc g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent (replace_Znth j (matrix_entry matrix minIndex j) l_lowcost) (replace_Znth j (undirected_edge minIndex j) l_edge_parent) (by omega) H41 hstep
  have hsp_core:
    (naive_C_Rules.IntArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (w))
    |-- (naive_C_Rules.IntArray.full selected_row ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) ((l_visited))))
  ** (naive_C_Rules.IntArray.full lowcost n (replace_Znth j (matrix_entry matrix minIndex j) l_lowcost)) := by
    sep_apply (merge_int selected_row j (Zlength (Znth minIndex matrix [])) (Znth j (Znth minIndex matrix []) 0) (Znth minIndex matrix []) (by rw[hrow];omega))
    sep_apply (merge_int visited j n (Znth j (replace_Znth minIndex 1 l_visited) 0) (replace_Znth minIndex 1 l_visited) (by omega))
    sep_apply (merge_int lowcost j n w l_lowcost (by omega))
    simp only[replace_Znth_Znth,H9,matrix_entry]
    try simp only[H9,H18,H25,H29,H37]
    cancel
  have hsp :
    (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (naive_C_Rules.IntArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (w))
    |-- (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (naive_C_Rules.IntArray.full selected_row ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) ((l_visited))))
  ** (naive_C_Rules.IntArray.full lowcost n (replace_Znth j (matrix_entry matrix minIndex j) l_lowcost)) := by
    sep_apply hsp_core
    entailer!
  have hp0 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : ((j + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : ((0 : Int) <= minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : (minIndex < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp8 : (src = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp9 : (2 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp10 : (n < INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp11 : (prim_input_weight_bound n 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp12 : (PrimEnv g src) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp13 : (INT_MIN <= min) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp14 : (min <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp15 : (1 <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp16 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp17 : (min = ((@Znth Int) (minIndex) ((l_lowcost0)) ((0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((s_after))) (Prim2_loop (g) (i)) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp19 : (growing_subgraph_state g (s)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp20 : (visited_matches_state g (s) (l_visited)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp21 : ((state_vertex_count ((s))) = i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp22 : (selected_edges_match_state g src (s) (l_edge_parent0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp23 : (lowcost_parent_match g (s) (l_lowcost0) (l_edge_parent0) 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp24 : (selected_parent_edge_is_min_cut_edge g (s) (l_edge_parent0) minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp25 : (selected_parent_pair g (s) (l_edge_parent0) minIndex (u) (v)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp26 : (selected_parent_add_to_mst g (s) (s_after) (l_edge_parent0) minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp27 : (growing_subgraph_state g (s_after)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp28 : (visited_matches_state g (s_after) ((@replace_Znth Int) (minIndex) (1) ((l_visited)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp29 : ((state_vertex_count ((s_after))) = (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp30 : (selected_edges_match_state g src (s_after) (l_edge_parent0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp31 : (lowcost_sum_matches_state (s_after) (l_lowcost0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp32 : (lowcost_values_in_range 1000000000 (l_lowcost0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp33 : (scan_matrix_row_prefix_update g matrix 1000000000 (s_after) minIndex (j + 1) (l_lowcost0) (l_edge_parent0) (replace_Znth j (matrix_entry matrix minIndex j) l_lowcost) (replace_Znth j (undirected_edge minIndex j) l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp34 : (lowcost_sum_matches_state (s_after) (replace_Znth j (matrix_entry matrix minIndex j) l_lowcost)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp35 : (lowcost_values_in_range 1000000000 (replace_Znth j (matrix_entry matrix minIndex j) l_lowcost)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp36 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp37 : ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(l_visited),(l_lowcost0),(replace_Znth j (matrix_entry matrix minIndex j) l_lowcost),(l_edge_parent0),(replace_Znth j (undirected_edge minIndex j) l_edge_parent),(s),(s_after),(u),(v), ?_⟩
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor

private noncomputable def canonical_prim_adjacency_matrix_entail_wit_13_2_boot : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (w : Int) (minIndex : Int) (j : Int) (i : Int) (min : Int) (selected_row : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : (w < ((@Znth Int) (j) (l_lowcost) ((0 : Int))))) (PreH2 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) = (0 : Int))) (PreH3 : (w = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))))) (PreH4 : (w ≠ 1000000000)) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j < n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= minIndex)) (PreH10 : (minIndex < n)) (PreH11 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH12 : (src = (0 : Int))) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000)) (PreH16 : (PrimEnv g src)) (PreH17 : (i = (0 : Int))) (PreH18 : (minIndex = (0 : Int))) (PreH19 : (min = (0 : Int))) (PreH20 : (s_after = (initSt (g) (src)))) (PreH21 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) ((0 : Int))) X)) (PreH22 : (growing_subgraph_state g s_after)) (PreH23 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH24 : ((state_vertex_count (s_after)) = 1)) (PreH25 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH26 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH27 : (l_lowcost0 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH28 : (l_edge_parent0 = (default_edge_list (n)))) (PreH29 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) (PreH30 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH31 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH32 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (selected_row))
  ** (naive_C_Rules.IntArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (w))
|--
  EX l_visited_2 : (List Int), EX l_lowcost0_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_edge_parent0_2 : (List E), EX l_edge_parent_2 : (List E), EX s_2 : St, EX s_after_2 : St,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (i = (0 : Int)) ” &&
  “ (minIndex = (0 : Int)) ” &&
  “ (min = (0 : Int)) ” &&
  “ (s_after_2 = (initSt (g) (src))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) ((0 : Int))) X) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ ((state_vertex_count (s_after_2)) = 1) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost0_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost0_2) ” &&
  “ (l_lowcost0_2 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (l_edge_parent0_2 = (default_edge_list (n))) ” &&
  “ (l_visited_2 = ((@repeat_Z Int) ((0 : Int)) (n))) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex (j + 1) l_lowcost0_2 l_edge_parent0_2 l_lowcost_2 l_edge_parent_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) ”
  &&  (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (selected_row))
  ** (naive_C_Rules.IntArray.full selected_row ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited_2)))
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (w : Int) (minIndex : Int) (j : Int) (i : Int) (min : Int) (selected_row : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : (w <= INT_MAX)) (PreH2 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) <= INT_MAX)) (PreH3 : (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))) <= INT_MAX)) (PreH4 : (w >= INT_MIN)) (PreH5 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) >= INT_MIN)) (PreH6 : (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))) >= INT_MIN)) (PreH7 : (w < ((@Znth Int) (j) (l_lowcost) ((0 : Int))))) (PreH8 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) = (0 : Int))) (PreH9 : (w = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))))) (PreH10 : (w ≠ 1000000000)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j < n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= minIndex)) (PreH16 : (minIndex < n)) (PreH17 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH18 : (src = (0 : Int))) (PreH19 : (2 <= n)) (PreH20 : (n < INT_MAX)) (PreH21 : (prim_input_weight_bound n 1000000000)) (PreH22 : (PrimEnv g src)) (PreH23 : (i = (0 : Int))) (PreH24 : (minIndex = (0 : Int))) (PreH25 : (min = (0 : Int))) (PreH26 : (s_after = (initSt (g) (src)))) (PreH27 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) ((0 : Int))) X)) (PreH28 : (growing_subgraph_state g s_after)) (PreH29 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH30 : ((state_vertex_count (s_after)) = 1)) (PreH31 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH32 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH33 : (l_lowcost0 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH34 : (l_edge_parent0 = (default_edge_list (n)))) (PreH35 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) (PreH36 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH37 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH38 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (naive_C_Rules.IntArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (w))
|--
  EX l_lowcost_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_2 : St,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (i = (0 : Int)) ” &&
  “ (minIndex = (0 : Int)) ” &&
  “ (min = (0 : Int)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((initSt (g) (src)))) (Prim2_loop (g) ((0 : Int))) X) ” &&
  “ (growing_subgraph_state g (initSt (g) (src))) ” &&
  “ (visited_matches_state g (initSt (g) (src)) ((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n))))) ” &&
  “ ((state_vertex_count ((initSt (g) (src)))) = 1) ” &&
  “ (lowcost_sum_matches_state (initSt (g) (src)) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (lowcost_values_in_range 1000000000 ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 (initSt (g) (src)) minIndex (j + 1) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) (default_edge_list (n)) l_lowcost_2 l_edge_parent_2) ” &&
  “ (lowcost_sum_matches_state (initSt (g) (src)) l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) ”
  &&  (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (naive_C_Rules.IntArray.full selected_row ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n)))))
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
)

theorem proof_of_prim_adjacency_matrix_entail_wit_13_2_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_goal.prim_adjacency_matrix_entail_wit_13_2_boot := by
  change canonical_prim_adjacency_matrix_entail_wit_13_2_boot
  unfold canonical_prim_adjacency_matrix_entail_wit_13_2_boot
  right
  intro matrix g src X n graph l_visited l_lowcost0 l_lowcost l_edge_parent0 l_edge_parent s s_after w minIndex j i min selected_row visited lowcost H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38
  have hcl_heap:
    (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (naive_C_Rules.IntArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (w))
    
    |-- “ Zlength l_lowcost=n ” := by
    prop_apply (naive_C_Rules.IntArray.missing_i_Zlength lowcost j 0 n l_lowcost)
    entailer!
  intro heap hh
  have hm:adjacency_matrix_model n matrix g 1000000000:=H17
  have hrow:=hm.1.2 minIndex (by omega)
  have hvj:=adjacency_matrix_vertex_in_graph n matrix g 1000000000 j hm (by omega)
  have hrow0:Zlength (Znth 0 matrix [])=n:=by simpa only[H24] using hrow
  have hcl:=hcl_heap heap hh
  have hjc:0≤j ∧ j<Zlength l_lowcost:=by rw[hcl];omega
  have hout:¬vvalid s_after.graph_in_state j:=by
    intro hv
    exact ((H29 j hvj).mpr hv) H8
  have hne:matrix_entry matrix minIndex j≠1000000000:=by simpa only[matrix_entry,←H9] using H10
  have hlt:matrix_entry matrix minIndex j<Znth j l_lowcost 0:=by simpa only[matrix_entry,←H9] using H7
  have hv:0≤matrix_entry matrix minIndex j ∧ matrix_entry matrix minIndex j≤1000000000:=by
    rcases hm.2.2.1 minIndex j (by omega) (by omega) with he|hb
    · exact False.elim (hne he)
    · exact ⟨hb.1,le_of_lt hb.2⟩
  have hstep:=scan_one_matrix_neighbor_update_take n g matrix 1000000000 s_after minIndex j l_lowcost l_edge_parent hm (by omega) (by omega) hout hne hlt
  have hsum:=lowcost_sum_matches_state_replace_outside g s_after l_lowcost j (matrix_entry matrix minIndex j) 1000000000 H28 hout hjc hv (by rw[hcl];exact H21) (fun v hv=>by rw[hcl];exact adjacency_matrix_vertex_bounds n matrix g 1000000000 v hm hv) H38 H37
  have hvalues:=lowcost_values_replace l_lowcost 1000000000 j (matrix_entry matrix minIndex j) hjc hv H38
  have hscan:=scan_matrix_row_prefix_update_snoc g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent (replace_Znth j (matrix_entry matrix minIndex j) l_lowcost) (replace_Znth j (undirected_edge minIndex j) l_edge_parent) (by omega) H36 hstep
  have hsp_core:
    (naive_C_Rules.IntArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (w))
    |-- (naive_C_Rules.IntArray.full selected_row ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n)))))
  ** (naive_C_Rules.IntArray.full lowcost n (replace_Znth j (matrix_entry matrix minIndex j) l_lowcost)) := by
    sep_apply (merge_int selected_row j (Zlength (Znth minIndex matrix [])) (Znth j (Znth minIndex matrix []) 0) (Znth minIndex matrix []) (by rw[hrow];omega))
    sep_apply (merge_int visited j n (Znth j (replace_Znth minIndex 1 l_visited) 0) (replace_Znth minIndex 1 l_visited) (by omega))
    sep_apply (merge_int lowcost j n w l_lowcost (by omega))
    simp only[replace_Znth_Znth,H9,matrix_entry]
    try simp only[H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0]
    cancel
  have hsp :
    (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (naive_C_Rules.IntArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (w))
    |-- (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (naive_C_Rules.IntArray.full selected_row ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n)))))
  ** (naive_C_Rules.IntArray.full lowcost n (replace_Znth j (matrix_entry matrix minIndex j) l_lowcost)) := by
    sep_apply hsp_core
    entailer!
  have hp0 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : ((j + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : ((0 : Int) <= minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : (minIndex < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp8 : (src = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp9 : (2 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp10 : (n < INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp11 : (prim_input_weight_bound n 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp12 : (PrimEnv g src) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp13 : (INT_MIN <= min) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp14 : (min <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp15 : (i = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp16 : (minIndex = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp17 : (min = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((initSt (g) (src)))) (Prim2_loop (g) ((0 : Int))) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp19 : (growing_subgraph_state g (initSt (g) (src))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp20 : (visited_matches_state g (initSt (g) (src)) ((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp21 : ((state_vertex_count ((initSt (g) (src)))) = 1) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp22 : (lowcost_sum_matches_state (initSt (g) (src)) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp23 : (lowcost_values_in_range 1000000000 ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp24 : (scan_matrix_row_prefix_update g matrix 1000000000 (initSt (g) (src)) minIndex (j + 1) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) (default_edge_list (n)) (replace_Znth j (matrix_entry matrix minIndex j) l_lowcost) (replace_Znth j (undirected_edge minIndex j) l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp25 : (lowcost_sum_matches_state (initSt (g) (src)) (replace_Znth j (matrix_entry matrix minIndex j) l_lowcost)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp26 : (lowcost_values_in_range 1000000000 (replace_Znth j (matrix_entry matrix minIndex j) l_lowcost)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp27 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp28 : ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(replace_Znth j (matrix_entry matrix minIndex j) l_lowcost),(replace_Znth j (undirected_edge minIndex j) l_edge_parent),(s), ?_⟩
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor

private noncomputable def canonical_prim_adjacency_matrix_entail_wit_13_3_boot : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (u : Int) (v : Int) (w : Int) (minIndex : Int) (j : Int) (i : Int) (min : Int) (selected_row : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : (w >= ((@Znth Int) (j) (l_lowcost) ((0 : Int))))) (PreH2 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) = (0 : Int))) (PreH3 : (w = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))))) (PreH4 : (w ≠ 1000000000)) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j < n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= minIndex)) (PreH10 : (minIndex < n)) (PreH11 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH12 : (src = (0 : Int))) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000)) (PreH16 : (PrimEnv g src)) (PreH17 : (1 <= i)) (PreH18 : (i < n)) (PreH19 : (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int))))) (PreH20 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) (PreH21 : (growing_subgraph_state g s)) (PreH22 : (visited_matches_state g s l_visited)) (PreH23 : ((state_vertex_count (s)) = i)) (PreH24 : (selected_edges_match_state g src s l_edge_parent0)) (PreH25 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000)) (PreH26 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex)) (PreH27 : (selected_parent_pair g s l_edge_parent0 minIndex u v)) (PreH28 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex)) (PreH29 : (growing_subgraph_state g s_after)) (PreH30 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH31 : ((state_vertex_count (s_after)) = (i + 1))) (PreH32 : (selected_edges_match_state g src s_after l_edge_parent0)) (PreH33 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH34 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH35 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH36 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH37 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (selected_row))
  ** (naive_C_Rules.IntArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_lowcost) ((0 : Int)))))
|--
  EX l_visited_2 : (List Int), EX l_lowcost0_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_edge_parent0_2 : (List E), EX l_edge_parent_2 : (List E), EX s_2 : St, EX s_after_2 : St, EX u_2 : Int, EX v_2 : Int,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ (min = ((@Znth Int) (minIndex) (l_lowcost0_2) ((0 : Int)))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited_2) ” &&
  “ ((state_vertex_count (s_2)) = i) ” &&
  “ (selected_edges_match_state g src s_2 l_edge_parent0_2) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost0_2 l_edge_parent0_2 1000000000) ” &&
  “ (selected_parent_edge_is_min_cut_edge g s_2 l_edge_parent0_2 minIndex) ” &&
  “ (selected_parent_pair g s_2 l_edge_parent0_2 minIndex u_2 v_2) ” &&
  “ (selected_parent_add_to_mst g s_2 s_after_2 l_edge_parent0_2 minIndex) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ ((state_vertex_count (s_after_2)) = (i + 1)) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent0_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost0_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost0_2) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex (j + 1) l_lowcost0_2 l_edge_parent0_2 l_lowcost_2 l_edge_parent_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) ”
  &&  (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (selected_row))
  ** (naive_C_Rules.IntArray.full selected_row ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited_2)))
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (u : Int) (v : Int) (w : Int) (minIndex : Int) (j : Int) (i : Int) (min : Int) (selected_row : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : (((@Znth Int) (j) (l_lowcost) ((0 : Int))) <= INT_MAX)) (PreH2 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) <= INT_MAX)) (PreH3 : (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))) <= INT_MAX)) (PreH4 : (((@Znth Int) (j) (l_lowcost) ((0 : Int))) >= INT_MIN)) (PreH5 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) >= INT_MIN)) (PreH6 : (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))) >= INT_MIN)) (PreH7 : (w >= ((@Znth Int) (j) (l_lowcost) ((0 : Int))))) (PreH8 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) = (0 : Int))) (PreH9 : (w = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))))) (PreH10 : (w ≠ 1000000000)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j < n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= minIndex)) (PreH16 : (minIndex < n)) (PreH17 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH18 : (src = (0 : Int))) (PreH19 : (2 <= n)) (PreH20 : (n < INT_MAX)) (PreH21 : (prim_input_weight_bound n 1000000000)) (PreH22 : (PrimEnv g src)) (PreH23 : (1 <= i)) (PreH24 : (i < n)) (PreH25 : (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int))))) (PreH26 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) (PreH27 : (growing_subgraph_state g s)) (PreH28 : (visited_matches_state g s l_visited)) (PreH29 : ((state_vertex_count (s)) = i)) (PreH30 : (selected_edges_match_state g src s l_edge_parent0)) (PreH31 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000)) (PreH32 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex)) (PreH33 : (selected_parent_pair g s l_edge_parent0 minIndex u v)) (PreH34 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex)) (PreH35 : (growing_subgraph_state g s_after)) (PreH36 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH37 : ((state_vertex_count (s_after)) = (i + 1))) (PreH38 : (selected_edges_match_state g src s_after l_edge_parent0)) (PreH39 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH40 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH41 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH42 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH43 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (naive_C_Rules.IntArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_lowcost) ((0 : Int)))))
|--
  EX l_visited_2 : (List Int), EX l_lowcost0_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_edge_parent0_2 : (List E), EX l_edge_parent_2 : (List E), EX s_2 : St, EX s_after_2 : St, EX u_2 : Int, EX v_2 : Int,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ (min = ((@Znth Int) (minIndex) (l_lowcost0_2) ((0 : Int)))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited_2) ” &&
  “ ((state_vertex_count (s_2)) = i) ” &&
  “ (selected_edges_match_state g src s_2 l_edge_parent0_2) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost0_2 l_edge_parent0_2 1000000000) ” &&
  “ (selected_parent_edge_is_min_cut_edge g s_2 l_edge_parent0_2 minIndex) ” &&
  “ (selected_parent_pair g s_2 l_edge_parent0_2 minIndex u_2 v_2) ” &&
  “ (selected_parent_add_to_mst g s_2 s_after_2 l_edge_parent0_2 minIndex) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ ((state_vertex_count (s_after_2)) = (i + 1)) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent0_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost0_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost0_2) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex (j + 1) l_lowcost0_2 l_edge_parent0_2 l_lowcost_2 l_edge_parent_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) ”
  &&  (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (naive_C_Rules.IntArray.full selected_row ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited_2)))
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
)

theorem proof_of_prim_adjacency_matrix_entail_wit_13_3_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_goal.prim_adjacency_matrix_entail_wit_13_3_boot := by
  change canonical_prim_adjacency_matrix_entail_wit_13_3_boot
  unfold canonical_prim_adjacency_matrix_entail_wit_13_3_boot
  right
  intro matrix g src X n graph l_visited l_lowcost0 l_lowcost l_edge_parent0 l_edge_parent s s_after u v w minIndex j i min selected_row visited lowcost H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43
  intro heap hh
  have hm:adjacency_matrix_model n matrix g 1000000000:=H17
  have hrow:=hm.1.2 minIndex (by omega)
  have hvj:=adjacency_matrix_vertex_in_graph n matrix g 1000000000 j hm (by omega)
  have hvmin:=adjacency_matrix_vertex_in_graph n matrix g 1000000000 minIndex hm (by omega)
  have hminlen:=H31.1 minIndex hvmin
  have hminval:=H40 minIndex hminlen.1
  have hstep:=scan_one_matrix_neighbor_update_skip g matrix 1000000000 s_after minIndex j l_lowcost l_edge_parent (Or.inr (Or.inr (by simpa only[matrix_entry,←H9] using H7)))
  have hscan:=scan_matrix_row_prefix_update_snoc g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent (l_lowcost) (l_edge_parent) (by omega) H41 hstep
  have hsp_core:
    (naive_C_Rules.IntArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_lowcost) ((0 : Int)))))
    |-- (naive_C_Rules.IntArray.full selected_row ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) ((l_visited))))
  ** (naive_C_Rules.IntArray.full lowcost n (l_lowcost)) := by
    sep_apply (merge_int selected_row j (Zlength (Znth minIndex matrix [])) (Znth j (Znth minIndex matrix []) 0) (Znth minIndex matrix []) (by rw[hrow];omega))
    sep_apply (merge_int visited j n (Znth j (replace_Znth minIndex 1 l_visited) 0) (replace_Znth minIndex 1 l_visited) (by omega))
    sep_apply (merge_int lowcost j n (Znth j l_lowcost 0) l_lowcost (by omega))
    simp only[replace_Znth_Znth]
    try simp only[H9,H18,H25,H29,H37]
    cancel
  have hsp :
    (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (naive_C_Rules.IntArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_lowcost) ((0 : Int)))))
    |-- (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (naive_C_Rules.IntArray.full selected_row ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) ((l_visited))))
  ** (naive_C_Rules.IntArray.full lowcost n (l_lowcost)) := by
    sep_apply hsp_core
    entailer!
  have hp0 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : ((j + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : ((0 : Int) <= minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : (minIndex < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp8 : (src = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp9 : (2 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp10 : (n < INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp11 : (prim_input_weight_bound n 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp12 : (PrimEnv g src) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp13 : (INT_MIN <= min) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp14 : (min <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp15 : (1 <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp16 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp17 : (min = ((@Znth Int) (minIndex) ((l_lowcost0)) ((0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((s_after))) (Prim2_loop (g) (i)) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp19 : (growing_subgraph_state g (s)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp20 : (visited_matches_state g (s) (l_visited)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp21 : ((state_vertex_count ((s))) = i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp22 : (selected_edges_match_state g src (s) (l_edge_parent0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp23 : (lowcost_parent_match g (s) (l_lowcost0) (l_edge_parent0) 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp24 : (selected_parent_edge_is_min_cut_edge g (s) (l_edge_parent0) minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp25 : (selected_parent_pair g (s) (l_edge_parent0) minIndex (u) (v)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp26 : (selected_parent_add_to_mst g (s) (s_after) (l_edge_parent0) minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp27 : (growing_subgraph_state g (s_after)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp28 : (visited_matches_state g (s_after) ((@replace_Znth Int) (minIndex) (1) ((l_visited)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp29 : ((state_vertex_count ((s_after))) = (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp30 : (selected_edges_match_state g src (s_after) (l_edge_parent0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp31 : (lowcost_sum_matches_state (s_after) (l_lowcost0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp32 : (lowcost_values_in_range 1000000000 (l_lowcost0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp33 : (scan_matrix_row_prefix_update g matrix 1000000000 (s_after) minIndex (j + 1) (l_lowcost0) (l_edge_parent0) (l_lowcost) (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp34 : (lowcost_sum_matches_state (s_after) (l_lowcost)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp35 : (lowcost_values_in_range 1000000000 (l_lowcost)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp36 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp37 : ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H25,H29,H37] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(l_visited),(l_lowcost0),(l_lowcost),(l_edge_parent0),(l_edge_parent),(s),(s_after),(u),(v), ?_⟩
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor

private noncomputable def canonical_prim_adjacency_matrix_entail_wit_13_4_boot : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (w : Int) (minIndex : Int) (j : Int) (i : Int) (min : Int) (selected_row : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : (w >= ((@Znth Int) (j) (l_lowcost) ((0 : Int))))) (PreH2 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) = (0 : Int))) (PreH3 : (w = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))))) (PreH4 : (w ≠ 1000000000)) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j < n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= minIndex)) (PreH10 : (minIndex < n)) (PreH11 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH12 : (src = (0 : Int))) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000)) (PreH16 : (PrimEnv g src)) (PreH17 : (i = (0 : Int))) (PreH18 : (minIndex = (0 : Int))) (PreH19 : (min = (0 : Int))) (PreH20 : (s_after = (initSt (g) (src)))) (PreH21 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) ((0 : Int))) X)) (PreH22 : (growing_subgraph_state g s_after)) (PreH23 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH24 : ((state_vertex_count (s_after)) = 1)) (PreH25 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH26 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH27 : (l_lowcost0 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH28 : (l_edge_parent0 = (default_edge_list (n)))) (PreH29 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) (PreH30 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH31 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH32 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (selected_row))
  ** (naive_C_Rules.IntArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_lowcost) ((0 : Int)))))
|--
  EX l_visited_2 : (List Int), EX l_lowcost0_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_edge_parent0_2 : (List E), EX l_edge_parent_2 : (List E), EX s_2 : St, EX s_after_2 : St,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (i = (0 : Int)) ” &&
  “ (minIndex = (0 : Int)) ” &&
  “ (min = (0 : Int)) ” &&
  “ (s_after_2 = (initSt (g) (src))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) ((0 : Int))) X) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ ((state_vertex_count (s_after_2)) = 1) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost0_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost0_2) ” &&
  “ (l_lowcost0_2 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (l_edge_parent0_2 = (default_edge_list (n))) ” &&
  “ (l_visited_2 = ((@repeat_Z Int) ((0 : Int)) (n))) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex (j + 1) l_lowcost0_2 l_edge_parent0_2 l_lowcost_2 l_edge_parent_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) ”
  &&  (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (selected_row))
  ** (naive_C_Rules.IntArray.full selected_row ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited_2)))
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (w : Int) (minIndex : Int) (j : Int) (i : Int) (min : Int) (selected_row : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : (((@Znth Int) (j) (l_lowcost) ((0 : Int))) <= INT_MAX)) (PreH2 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) <= INT_MAX)) (PreH3 : (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))) <= INT_MAX)) (PreH4 : (((@Znth Int) (j) (l_lowcost) ((0 : Int))) >= INT_MIN)) (PreH5 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) >= INT_MIN)) (PreH6 : (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))) >= INT_MIN)) (PreH7 : (w >= ((@Znth Int) (j) (l_lowcost) ((0 : Int))))) (PreH8 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) = (0 : Int))) (PreH9 : (w = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))))) (PreH10 : (w ≠ 1000000000)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j < n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= minIndex)) (PreH16 : (minIndex < n)) (PreH17 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH18 : (src = (0 : Int))) (PreH19 : (2 <= n)) (PreH20 : (n < INT_MAX)) (PreH21 : (prim_input_weight_bound n 1000000000)) (PreH22 : (PrimEnv g src)) (PreH23 : (i = (0 : Int))) (PreH24 : (minIndex = (0 : Int))) (PreH25 : (min = (0 : Int))) (PreH26 : (s_after = (initSt (g) (src)))) (PreH27 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) ((0 : Int))) X)) (PreH28 : (growing_subgraph_state g s_after)) (PreH29 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH30 : ((state_vertex_count (s_after)) = 1)) (PreH31 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH32 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH33 : (l_lowcost0 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH34 : (l_edge_parent0 = (default_edge_list (n)))) (PreH35 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) (PreH36 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH37 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH38 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (naive_C_Rules.IntArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_lowcost) ((0 : Int)))))
|--
  EX l_lowcost_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_2 : St,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (i = (0 : Int)) ” &&
  “ (minIndex = (0 : Int)) ” &&
  “ (min = (0 : Int)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((initSt (g) (src)))) (Prim2_loop (g) ((0 : Int))) X) ” &&
  “ (growing_subgraph_state g (initSt (g) (src))) ” &&
  “ (visited_matches_state g (initSt (g) (src)) ((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n))))) ” &&
  “ ((state_vertex_count ((initSt (g) (src)))) = 1) ” &&
  “ (lowcost_sum_matches_state (initSt (g) (src)) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (lowcost_values_in_range 1000000000 ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 (initSt (g) (src)) minIndex (j + 1) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) (default_edge_list (n)) l_lowcost_2 l_edge_parent_2) ” &&
  “ (lowcost_sum_matches_state (initSt (g) (src)) l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) ”
  &&  (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (naive_C_Rules.IntArray.full selected_row ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n)))))
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
)

theorem proof_of_prim_adjacency_matrix_entail_wit_13_4_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_goal.prim_adjacency_matrix_entail_wit_13_4_boot := by
  change canonical_prim_adjacency_matrix_entail_wit_13_4_boot
  unfold canonical_prim_adjacency_matrix_entail_wit_13_4_boot
  right
  intro matrix g src X n graph l_visited l_lowcost0 l_lowcost l_edge_parent0 l_edge_parent s s_after w minIndex j i min selected_row visited lowcost H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38
  intro heap hh
  have hm:adjacency_matrix_model n matrix g 1000000000:=H17
  have hrow:=hm.1.2 minIndex (by omega)
  have hvj:=adjacency_matrix_vertex_in_graph n matrix g 1000000000 j hm (by omega)
  have hrow0:Zlength (Znth 0 matrix [])=n:=by simpa only[H24] using hrow
  have hstep:=scan_one_matrix_neighbor_update_skip g matrix 1000000000 s_after minIndex j l_lowcost l_edge_parent (Or.inr (Or.inr (by simpa only[matrix_entry,←H9] using H7)))
  have hscan:=scan_matrix_row_prefix_update_snoc g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent (l_lowcost) (l_edge_parent) (by omega) H36 hstep
  have hsp_core:
    (naive_C_Rules.IntArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_lowcost) ((0 : Int)))))
    |-- (naive_C_Rules.IntArray.full selected_row ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n)))))
  ** (naive_C_Rules.IntArray.full lowcost n (l_lowcost)) := by
    sep_apply (merge_int selected_row j (Zlength (Znth minIndex matrix [])) (Znth j (Znth minIndex matrix []) 0) (Znth minIndex matrix []) (by rw[hrow];omega))
    sep_apply (merge_int visited j n (Znth j (replace_Znth minIndex 1 l_visited) 0) (replace_Znth minIndex 1 l_visited) (by omega))
    sep_apply (merge_int lowcost j n (Znth j l_lowcost 0) l_lowcost (by omega))
    simp only[replace_Znth_Znth]
    try simp only[H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0]
    cancel
  have hsp :
    (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (naive_C_Rules.IntArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_lowcost) ((0 : Int)))))
    |-- (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (naive_C_Rules.IntArray.full selected_row ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n)))))
  ** (naive_C_Rules.IntArray.full lowcost n (l_lowcost)) := by
    sep_apply hsp_core
    entailer!
  have hp0 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : ((j + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : ((0 : Int) <= minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : (minIndex < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp8 : (src = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp9 : (2 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp10 : (n < INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp11 : (prim_input_weight_bound n 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp12 : (PrimEnv g src) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp13 : (INT_MIN <= min) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp14 : (min <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp15 : (i = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp16 : (minIndex = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp17 : (min = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((initSt (g) (src)))) (Prim2_loop (g) ((0 : Int))) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp19 : (growing_subgraph_state g (initSt (g) (src))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp20 : (visited_matches_state g (initSt (g) (src)) ((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp21 : ((state_vertex_count ((initSt (g) (src)))) = 1) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp22 : (lowcost_sum_matches_state (initSt (g) (src)) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp23 : (lowcost_values_in_range 1000000000 ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp24 : (scan_matrix_row_prefix_update g matrix 1000000000 (initSt (g) (src)) minIndex (j + 1) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) (default_edge_list (n)) (l_lowcost) (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp25 : (lowcost_sum_matches_state (initSt (g) (src)) (l_lowcost)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp26 : (lowcost_values_in_range 1000000000 (l_lowcost)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp27 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp28 : ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H18,H23,H24,H25,H26,H30,H33,H34,H35,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(l_lowcost),(l_edge_parent),(s), ?_⟩
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor

private noncomputable def canonical_prim_adjacency_matrix_entail_wit_13_5_boot : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (w : Int) (minIndex : Int) (j : Int) (i : Int) (min : Int) (selected_row : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) ≠ (0 : Int))) (PreH2 : (w = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))))) (PreH3 : (w ≠ 1000000000)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= minIndex)) (PreH9 : (minIndex < n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH11 : (src = (0 : Int))) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (prim_input_weight_bound n 1000000000)) (PreH15 : (PrimEnv g src)) (PreH16 : (i = (0 : Int))) (PreH17 : (minIndex = (0 : Int))) (PreH18 : (min = (0 : Int))) (PreH19 : (s_after = (initSt (g) (src)))) (PreH20 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) ((0 : Int))) X)) (PreH21 : (growing_subgraph_state g s_after)) (PreH22 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH23 : ((state_vertex_count (s_after)) = 1)) (PreH24 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH25 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH26 : (l_lowcost0 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH27 : (l_edge_parent0 = (default_edge_list (n)))) (PreH28 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) (PreH29 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH30 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH31 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (selected_row))
  ** (naive_C_Rules.IntArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_lowcost) ((0 : Int)))))
|--
  EX l_visited_2 : (List Int), EX l_lowcost0_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_edge_parent0_2 : (List E), EX l_edge_parent_2 : (List E), EX s_2 : St, EX s_after_2 : St,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (i = (0 : Int)) ” &&
  “ (minIndex = (0 : Int)) ” &&
  “ (min = (0 : Int)) ” &&
  “ (s_after_2 = (initSt (g) (src))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) ((0 : Int))) X) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ ((state_vertex_count (s_after_2)) = 1) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost0_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost0_2) ” &&
  “ (l_lowcost0_2 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (l_edge_parent0_2 = (default_edge_list (n))) ” &&
  “ (l_visited_2 = ((@repeat_Z Int) ((0 : Int)) (n))) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex (j + 1) l_lowcost0_2 l_edge_parent0_2 l_lowcost_2 l_edge_parent_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) ”
  &&  (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (selected_row))
  ** (naive_C_Rules.IntArray.full selected_row ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited_2)))
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (w : Int) (minIndex : Int) (j : Int) (i : Int) (min : Int) (selected_row : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : (((@Znth Int) (j) (l_lowcost) ((0 : Int))) <= INT_MAX)) (PreH2 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) <= INT_MAX)) (PreH3 : (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))) <= INT_MAX)) (PreH4 : (((@Znth Int) (j) (l_lowcost) ((0 : Int))) >= INT_MIN)) (PreH5 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) >= INT_MIN)) (PreH6 : (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))) >= INT_MIN)) (PreH7 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) ≠ (0 : Int))) (PreH8 : (w = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))))) (PreH9 : (w ≠ 1000000000)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j < n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= minIndex)) (PreH15 : (minIndex < n)) (PreH16 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH17 : (src = (0 : Int))) (PreH18 : (2 <= n)) (PreH19 : (n < INT_MAX)) (PreH20 : (prim_input_weight_bound n 1000000000)) (PreH21 : (PrimEnv g src)) (PreH22 : (i = (0 : Int))) (PreH23 : (minIndex = (0 : Int))) (PreH24 : (min = (0 : Int))) (PreH25 : (s_after = (initSt (g) (src)))) (PreH26 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) ((0 : Int))) X)) (PreH27 : (growing_subgraph_state g s_after)) (PreH28 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH29 : ((state_vertex_count (s_after)) = 1)) (PreH30 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH31 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH32 : (l_lowcost0 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH33 : (l_edge_parent0 = (default_edge_list (n)))) (PreH34 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) (PreH35 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH36 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH37 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (naive_C_Rules.IntArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_lowcost) ((0 : Int)))))
|--
  EX l_lowcost_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_2 : St,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (i = (0 : Int)) ” &&
  “ (minIndex = (0 : Int)) ” &&
  “ (min = (0 : Int)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((initSt (g) (src)))) (Prim2_loop (g) ((0 : Int))) X) ” &&
  “ (growing_subgraph_state g (initSt (g) (src))) ” &&
  “ (visited_matches_state g (initSt (g) (src)) ((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n))))) ” &&
  “ ((state_vertex_count ((initSt (g) (src)))) = 1) ” &&
  “ (lowcost_sum_matches_state (initSt (g) (src)) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (lowcost_values_in_range 1000000000 ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 (initSt (g) (src)) minIndex (j + 1) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) (default_edge_list (n)) l_lowcost_2 l_edge_parent_2) ” &&
  “ (lowcost_sum_matches_state (initSt (g) (src)) l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) ”
  &&  (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (naive_C_Rules.IntArray.full selected_row ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n)))))
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
)

theorem proof_of_prim_adjacency_matrix_entail_wit_13_5_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_goal.prim_adjacency_matrix_entail_wit_13_5_boot := by
  change canonical_prim_adjacency_matrix_entail_wit_13_5_boot
  unfold canonical_prim_adjacency_matrix_entail_wit_13_5_boot
  right
  intro matrix g src X n graph l_visited l_lowcost0 l_lowcost l_edge_parent0 l_edge_parent s s_after w minIndex j i min selected_row visited lowcost H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37
  intro heap hh
  have hm:adjacency_matrix_model n matrix g 1000000000:=H16
  have hrow:=hm.1.2 minIndex (by omega)
  have hvj:=adjacency_matrix_vertex_in_graph n matrix g 1000000000 j hm (by omega)
  have hrow0:Zlength (Znth 0 matrix [])=n:=by simpa only[H23] using hrow
  have hstep:=scan_one_matrix_neighbor_update_skip g matrix 1000000000 s_after minIndex j l_lowcost l_edge_parent (Or.inl ((H28 j hvj).mp H7))
  have hscan:=scan_matrix_row_prefix_update_snoc g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent (l_lowcost) (l_edge_parent) (by omega) H35 hstep
  have hsp_core:
    (naive_C_Rules.IntArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_lowcost) ((0 : Int)))))
    |-- (naive_C_Rules.IntArray.full selected_row ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n)))))
  ** (naive_C_Rules.IntArray.full lowcost n (l_lowcost)) := by
    sep_apply (merge_int selected_row j (Zlength (Znth minIndex matrix [])) (Znth j (Znth minIndex matrix []) 0) (Znth minIndex matrix []) (by rw[hrow];omega))
    sep_apply (merge_int visited j n (Znth j (replace_Znth minIndex 1 l_visited) 0) (replace_Znth minIndex 1 l_visited) (by omega))
    sep_apply (merge_int lowcost j n (Znth j l_lowcost 0) l_lowcost (by omega))
    simp only[replace_Znth_Znth]
    try simp only[H8,H17,H22,H23,H24,H25,H29,H32,H33,H34,hrow0]
    cancel
  have hsp :
    (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (naive_C_Rules.IntArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_lowcost) ((0 : Int)))))
    |-- (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (naive_C_Rules.IntArray.full selected_row ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n)))))
  ** (naive_C_Rules.IntArray.full lowcost n (l_lowcost)) := by
    sep_apply hsp_core
    entailer!
  have hp0 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H22,H23,H24,H25,H29,H32,H33,H34,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : ((j + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H22,H23,H24,H25,H29,H32,H33,H34,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H22,H23,H24,H25,H29,H32,H33,H34,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H22,H23,H24,H25,H29,H32,H33,H34,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : ((0 : Int) <= minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H22,H23,H24,H25,H29,H32,H33,H34,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : (minIndex < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H22,H23,H24,H25,H29,H32,H33,H34,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H22,H23,H24,H25,H29,H32,H33,H34,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H22,H23,H24,H25,H29,H32,H33,H34,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp8 : (src = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H22,H23,H24,H25,H29,H32,H33,H34,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp9 : (2 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H22,H23,H24,H25,H29,H32,H33,H34,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp10 : (n < INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H22,H23,H24,H25,H29,H32,H33,H34,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp11 : (prim_input_weight_bound n 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H22,H23,H24,H25,H29,H32,H33,H34,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp12 : (PrimEnv g src) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H22,H23,H24,H25,H29,H32,H33,H34,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp13 : (INT_MIN <= min) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H22,H23,H24,H25,H29,H32,H33,H34,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp14 : (min <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H22,H23,H24,H25,H29,H32,H33,H34,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp15 : (i = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H22,H23,H24,H25,H29,H32,H33,H34,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp16 : (minIndex = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H22,H23,H24,H25,H29,H32,H33,H34,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp17 : (min = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H22,H23,H24,H25,H29,H32,H33,H34,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((initSt (g) (src)))) (Prim2_loop (g) ((0 : Int))) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H22,H23,H24,H25,H29,H32,H33,H34,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp19 : (growing_subgraph_state g (initSt (g) (src))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H22,H23,H24,H25,H29,H32,H33,H34,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp20 : (visited_matches_state g (initSt (g) (src)) ((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H22,H23,H24,H25,H29,H32,H33,H34,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp21 : ((state_vertex_count ((initSt (g) (src)))) = 1) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H22,H23,H24,H25,H29,H32,H33,H34,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp22 : (lowcost_sum_matches_state (initSt (g) (src)) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H22,H23,H24,H25,H29,H32,H33,H34,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp23 : (lowcost_values_in_range 1000000000 ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H22,H23,H24,H25,H29,H32,H33,H34,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp24 : (scan_matrix_row_prefix_update g matrix 1000000000 (initSt (g) (src)) minIndex (j + 1) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) (default_edge_list (n)) (l_lowcost) (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H22,H23,H24,H25,H29,H32,H33,H34,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp25 : (lowcost_sum_matches_state (initSt (g) (src)) (l_lowcost)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H22,H23,H24,H25,H29,H32,H33,H34,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp26 : (lowcost_values_in_range 1000000000 (l_lowcost)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H22,H23,H24,H25,H29,H32,H33,H34,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp27 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H22,H23,H24,H25,H29,H32,H33,H34,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp28 : ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H22,H23,H24,H25,H29,H32,H33,H34,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(l_lowcost),(l_edge_parent),(s), ?_⟩
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor

private noncomputable def canonical_prim_adjacency_matrix_entail_wit_13_6_boot : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (u : Int) (v : Int) (w : Int) (minIndex : Int) (j : Int) (i : Int) (min : Int) (selected_row : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) ≠ (0 : Int))) (PreH2 : (w = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))))) (PreH3 : (w ≠ 1000000000)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= minIndex)) (PreH9 : (minIndex < n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH11 : (src = (0 : Int))) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (prim_input_weight_bound n 1000000000)) (PreH15 : (PrimEnv g src)) (PreH16 : (1 <= i)) (PreH17 : (i < n)) (PreH18 : (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int))))) (PreH19 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) (PreH20 : (growing_subgraph_state g s)) (PreH21 : (visited_matches_state g s l_visited)) (PreH22 : ((state_vertex_count (s)) = i)) (PreH23 : (selected_edges_match_state g src s l_edge_parent0)) (PreH24 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000)) (PreH25 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex)) (PreH26 : (selected_parent_pair g s l_edge_parent0 minIndex u v)) (PreH27 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex)) (PreH28 : (growing_subgraph_state g s_after)) (PreH29 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH30 : ((state_vertex_count (s_after)) = (i + 1))) (PreH31 : (selected_edges_match_state g src s_after l_edge_parent0)) (PreH32 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH33 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH34 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH35 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH36 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (selected_row))
  ** (naive_C_Rules.IntArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_lowcost) ((0 : Int)))))
|--
  EX l_visited_2 : (List Int), EX l_lowcost0_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_edge_parent0_2 : (List E), EX l_edge_parent_2 : (List E), EX s_2 : St, EX s_after_2 : St, EX u_2 : Int, EX v_2 : Int,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ (min = ((@Znth Int) (minIndex) (l_lowcost0_2) ((0 : Int)))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited_2) ” &&
  “ ((state_vertex_count (s_2)) = i) ” &&
  “ (selected_edges_match_state g src s_2 l_edge_parent0_2) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost0_2 l_edge_parent0_2 1000000000) ” &&
  “ (selected_parent_edge_is_min_cut_edge g s_2 l_edge_parent0_2 minIndex) ” &&
  “ (selected_parent_pair g s_2 l_edge_parent0_2 minIndex u_2 v_2) ” &&
  “ (selected_parent_add_to_mst g s_2 s_after_2 l_edge_parent0_2 minIndex) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ ((state_vertex_count (s_after_2)) = (i + 1)) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent0_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost0_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost0_2) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex (j + 1) l_lowcost0_2 l_edge_parent0_2 l_lowcost_2 l_edge_parent_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) ”
  &&  (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (selected_row))
  ** (naive_C_Rules.IntArray.full selected_row ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited_2)))
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (u : Int) (v : Int) (w : Int) (minIndex : Int) (j : Int) (i : Int) (min : Int) (selected_row : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : (((@Znth Int) (j) (l_lowcost) ((0 : Int))) <= INT_MAX)) (PreH2 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) <= INT_MAX)) (PreH3 : (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))) <= INT_MAX)) (PreH4 : (((@Znth Int) (j) (l_lowcost) ((0 : Int))) >= INT_MIN)) (PreH5 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) >= INT_MIN)) (PreH6 : (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))) >= INT_MIN)) (PreH7 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) ≠ (0 : Int))) (PreH8 : (w = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))))) (PreH9 : (w ≠ 1000000000)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j < n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= minIndex)) (PreH15 : (minIndex < n)) (PreH16 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH17 : (src = (0 : Int))) (PreH18 : (2 <= n)) (PreH19 : (n < INT_MAX)) (PreH20 : (prim_input_weight_bound n 1000000000)) (PreH21 : (PrimEnv g src)) (PreH22 : (1 <= i)) (PreH23 : (i < n)) (PreH24 : (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int))))) (PreH25 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) (PreH26 : (growing_subgraph_state g s)) (PreH27 : (visited_matches_state g s l_visited)) (PreH28 : ((state_vertex_count (s)) = i)) (PreH29 : (selected_edges_match_state g src s l_edge_parent0)) (PreH30 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000)) (PreH31 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex)) (PreH32 : (selected_parent_pair g s l_edge_parent0 minIndex u v)) (PreH33 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex)) (PreH34 : (growing_subgraph_state g s_after)) (PreH35 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH36 : ((state_vertex_count (s_after)) = (i + 1))) (PreH37 : (selected_edges_match_state g src s_after l_edge_parent0)) (PreH38 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH39 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH40 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH41 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH42 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (naive_C_Rules.IntArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_lowcost) ((0 : Int)))))
|--
  EX l_visited_2 : (List Int), EX l_lowcost0_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_edge_parent0_2 : (List E), EX l_edge_parent_2 : (List E), EX s_2 : St, EX s_after_2 : St, EX u_2 : Int, EX v_2 : Int,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ (min = ((@Znth Int) (minIndex) (l_lowcost0_2) ((0 : Int)))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited_2) ” &&
  “ ((state_vertex_count (s_2)) = i) ” &&
  “ (selected_edges_match_state g src s_2 l_edge_parent0_2) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost0_2 l_edge_parent0_2 1000000000) ” &&
  “ (selected_parent_edge_is_min_cut_edge g s_2 l_edge_parent0_2 minIndex) ” &&
  “ (selected_parent_pair g s_2 l_edge_parent0_2 minIndex u_2 v_2) ” &&
  “ (selected_parent_add_to_mst g s_2 s_after_2 l_edge_parent0_2 minIndex) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ ((state_vertex_count (s_after_2)) = (i + 1)) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent0_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost0_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost0_2) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex (j + 1) l_lowcost0_2 l_edge_parent0_2 l_lowcost_2 l_edge_parent_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) ”
  &&  (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (naive_C_Rules.IntArray.full selected_row ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited_2)))
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
)

theorem proof_of_prim_adjacency_matrix_entail_wit_13_6_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_goal.prim_adjacency_matrix_entail_wit_13_6_boot := by
  change canonical_prim_adjacency_matrix_entail_wit_13_6_boot
  unfold canonical_prim_adjacency_matrix_entail_wit_13_6_boot
  right
  intro matrix g src X n graph l_visited l_lowcost0 l_lowcost l_edge_parent0 l_edge_parent s s_after u v w minIndex j i min selected_row visited lowcost H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42
  intro heap hh
  have hm:adjacency_matrix_model n matrix g 1000000000:=H16
  have hrow:=hm.1.2 minIndex (by omega)
  have hvj:=adjacency_matrix_vertex_in_graph n matrix g 1000000000 j hm (by omega)
  have hvmin:=adjacency_matrix_vertex_in_graph n matrix g 1000000000 minIndex hm (by omega)
  have hminlen:=H30.1 minIndex hvmin
  have hminval:=H39 minIndex hminlen.1
  have hstep:=scan_one_matrix_neighbor_update_skip g matrix 1000000000 s_after minIndex j l_lowcost l_edge_parent (Or.inl ((H35 j hvj).mp H7))
  have hscan:=scan_matrix_row_prefix_update_snoc g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent (l_lowcost) (l_edge_parent) (by omega) H40 hstep
  have hsp_core:
    (naive_C_Rules.IntArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_lowcost) ((0 : Int)))))
    |-- (naive_C_Rules.IntArray.full selected_row ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) ((l_visited))))
  ** (naive_C_Rules.IntArray.full lowcost n (l_lowcost)) := by
    sep_apply (merge_int selected_row j (Zlength (Znth minIndex matrix [])) (Znth j (Znth minIndex matrix []) 0) (Znth minIndex matrix []) (by rw[hrow];omega))
    sep_apply (merge_int visited j n (Znth j (replace_Znth minIndex 1 l_visited) 0) (replace_Znth minIndex 1 l_visited) (by omega))
    sep_apply (merge_int lowcost j n (Znth j l_lowcost 0) l_lowcost (by omega))
    simp only[replace_Znth_Znth]
    try simp only[H8,H17,H24,H28,H36]
    cancel
  have hsp :
    (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (naive_C_Rules.IntArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_lowcost) ((0 : Int)))))
    |-- (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (naive_C_Rules.IntArray.full selected_row ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) ((l_visited))))
  ** (naive_C_Rules.IntArray.full lowcost n (l_lowcost)) := by
    sep_apply hsp_core
    entailer!
  have hp0 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H24,H28,H36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : ((j + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H24,H28,H36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H24,H28,H36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H24,H28,H36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : ((0 : Int) <= minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H24,H28,H36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : (minIndex < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H24,H28,H36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H24,H28,H36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H24,H28,H36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp8 : (src = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H24,H28,H36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp9 : (2 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H24,H28,H36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp10 : (n < INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H24,H28,H36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp11 : (prim_input_weight_bound n 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H24,H28,H36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp12 : (PrimEnv g src) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H24,H28,H36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp13 : (INT_MIN <= min) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H24,H28,H36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp14 : (min <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H24,H28,H36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp15 : (1 <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H24,H28,H36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp16 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H24,H28,H36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp17 : (min = ((@Znth Int) (minIndex) ((l_lowcost0)) ((0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H24,H28,H36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((s_after))) (Prim2_loop (g) (i)) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H24,H28,H36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp19 : (growing_subgraph_state g (s)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H24,H28,H36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp20 : (visited_matches_state g (s) (l_visited)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H24,H28,H36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp21 : ((state_vertex_count ((s))) = i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H24,H28,H36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp22 : (selected_edges_match_state g src (s) (l_edge_parent0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H24,H28,H36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp23 : (lowcost_parent_match g (s) (l_lowcost0) (l_edge_parent0) 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H24,H28,H36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp24 : (selected_parent_edge_is_min_cut_edge g (s) (l_edge_parent0) minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H24,H28,H36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp25 : (selected_parent_pair g (s) (l_edge_parent0) minIndex (u) (v)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H24,H28,H36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp26 : (selected_parent_add_to_mst g (s) (s_after) (l_edge_parent0) minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H24,H28,H36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp27 : (growing_subgraph_state g (s_after)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H24,H28,H36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp28 : (visited_matches_state g (s_after) ((@replace_Znth Int) (minIndex) (1) ((l_visited)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H24,H28,H36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp29 : ((state_vertex_count ((s_after))) = (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H24,H28,H36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp30 : (selected_edges_match_state g src (s_after) (l_edge_parent0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H24,H28,H36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp31 : (lowcost_sum_matches_state (s_after) (l_lowcost0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H24,H28,H36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp32 : (lowcost_values_in_range 1000000000 (l_lowcost0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H24,H28,H36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp33 : (scan_matrix_row_prefix_update g matrix 1000000000 (s_after) minIndex (j + 1) (l_lowcost0) (l_edge_parent0) (l_lowcost) (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H24,H28,H36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp34 : (lowcost_sum_matches_state (s_after) (l_lowcost)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H24,H28,H36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp35 : (lowcost_values_in_range 1000000000 (l_lowcost)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H24,H28,H36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp36 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H24,H28,H36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp37 : ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H17,H24,H28,H36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(l_visited),(l_lowcost0),(l_lowcost),(l_edge_parent0),(l_edge_parent),(s),(s_after),(u),(v), ?_⟩
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor

private noncomputable def canonical_prim_adjacency_matrix_entail_wit_13_7_boot : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (row_ptr : Int) (j : Int) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : ((Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int)) = 1000000000)) (PreH2 : (j < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH11 : (src = (0 : Int))) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (prim_input_weight_bound n 1000000000)) (PreH15 : (PrimEnv g src)) (PreH16 : (INT_MIN <= min)) (PreH17 : (min <= INT_MAX)) (PreH18 : (i = (0 : Int))) (PreH19 : (minIndex = (0 : Int))) (PreH20 : (min = (0 : Int))) (PreH21 : (s_after = (initSt (g) (src)))) (PreH22 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) ((0 : Int))) X)) (PreH23 : (growing_subgraph_state g s_after)) (PreH24 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH25 : ((state_vertex_count (s_after)) = 1)) (PreH26 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH27 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH28 : (l_lowcost0 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH29 : (l_edge_parent0 = (default_edge_list (n)))) (PreH30 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) (PreH31 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH32 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH33 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH34 : ((0 : Int) <= j)) (PreH35 : (j <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))))) ,
  (naive_C_Rules.IntArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
|--
  EX l_visited_2 : (List Int), EX l_lowcost0_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_edge_parent0_2 : (List E), EX l_edge_parent_2 : (List E), EX s_2 : St, EX s_after_2 : St,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (i = (0 : Int)) ” &&
  “ (minIndex = (0 : Int)) ” &&
  “ (min = (0 : Int)) ” &&
  “ (s_after_2 = (initSt (g) (src))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) ((0 : Int))) X) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ ((state_vertex_count (s_after_2)) = 1) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost0_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost0_2) ” &&
  “ (l_lowcost0_2 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) ” &&
  “ (l_edge_parent0_2 = (default_edge_list (n))) ” &&
  “ (l_visited_2 = ((@repeat_Z Int) ((0 : Int)) (n))) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex (j + 1) l_lowcost0_2 l_edge_parent0_2 l_lowcost_2 l_edge_parent_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) ”
  &&  (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.IntArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited_2)))
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (j : Int) (i : Int) (minIndex : Int) (min : Int) ,
forall (PreH1 : ((Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int)) = 1000000000)) (PreH2 : (j < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH11 : (src = (0 : Int))) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (prim_input_weight_bound n 1000000000)) (PreH15 : (PrimEnv g src)) (PreH16 : (INT_MIN <= min)) (PreH17 : (min <= INT_MAX)) (PreH18 : (i = (0 : Int))) (PreH19 : (minIndex = (0 : Int))) (PreH20 : (min = (0 : Int))) (PreH21 : (s_after = (initSt (g) (src)))) (PreH22 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) ((0 : Int))) X)) (PreH23 : (growing_subgraph_state g s_after)) (PreH24 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH25 : ((state_vertex_count (s_after)) = 1)) (PreH26 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH27 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH28 : (l_lowcost0 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH29 : (l_edge_parent0 = (default_edge_list (n)))) (PreH30 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) (PreH31 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH32 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH33 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH34 : ((0 : Int) <= j)) (PreH35 : (j <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))))) ,
  TT && emp 
|--
  EX l_edge_parent_2 : (List E), EX s_2 : St,
  “ (((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (n)))) = ((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int)))))))))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int)))))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((initSt (g) ((0 : Int))))) (Prim2_loop (g) ((0 : Int))) X) ” &&
  “ (growing_subgraph_state g (initSt (g) ((0 : Int)))) ” &&
  “ (visited_matches_state g (initSt (g) ((0 : Int))) ((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int)))))))))) ” &&
  “ ((state_vertex_count ((initSt (g) ((0 : Int))))) = 1) ” &&
  “ (lowcost_sum_matches_state (initSt (g) ((0 : Int))) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int)))))))))) ” &&
  “ (lowcost_values_in_range 1000000000 ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int)))))))))) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 (initSt (g) ((0 : Int))) (0 : Int) (j + 1) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int))))))))) (default_edge_list (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int))))))) l_lowcost l_edge_parent_2) ” &&
  “ (lowcost_sum_matches_state (initSt (g) ((0 : Int))) l_lowcost) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int)))))) ”
  &&  emp
)

theorem proof_of_prim_adjacency_matrix_entail_wit_13_7_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_goal.prim_adjacency_matrix_entail_wit_13_7_boot := by
  change canonical_prim_adjacency_matrix_entail_wit_13_7_boot
  unfold canonical_prim_adjacency_matrix_entail_wit_13_7_boot
  right
  intro matrix g src X n l_visited l_lowcost0 l_lowcost l_edge_parent0 l_edge_parent s s_after j i minIndex min H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35
  intro heap hh
  have hm:adjacency_matrix_model n matrix g 1000000000:=H10
  have hrow:=hm.1.2 minIndex (by omega)
  have hvj:=adjacency_matrix_vertex_in_graph n matrix g 1000000000 j hm (by omega)
  have hrow0:Zlength (Znth 0 matrix [])=n:=by simpa only[H19] using hrow
  have hstep:=scan_one_matrix_neighbor_update_skip g matrix 1000000000 s_after minIndex j l_lowcost l_edge_parent (Or.inr (Or.inl H1))
  have hscan:=scan_matrix_row_prefix_update_snoc g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent (l_lowcost) (l_edge_parent) (by omega) H31 hstep
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (n)))) = ((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int)))))))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H18,H19,H20,H21,H25,H28,H29,H30,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H18,H19,H20,H21,H25,H28,H29,H30,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int)))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H18,H19,H20,H21,H25,H28,H29,H30,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((initSt (g) ((0 : Int))))) (Prim2_loop (g) ((0 : Int))) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H18,H19,H20,H21,H25,H28,H29,H30,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : (growing_subgraph_state g (initSt (g) ((0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H18,H19,H20,H21,H25,H28,H29,H30,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : (visited_matches_state g (initSt (g) ((0 : Int))) ((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int)))))))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H18,H19,H20,H21,H25,H28,H29,H30,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : ((state_vertex_count ((initSt (g) ((0 : Int))))) = 1) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H18,H19,H20,H21,H25,H28,H29,H30,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : (lowcost_sum_matches_state (initSt (g) ((0 : Int))) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int)))))))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H18,H19,H20,H21,H25,H28,H29,H30,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp8 : (lowcost_values_in_range 1000000000 ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int)))))))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H18,H19,H20,H21,H25,H28,H29,H30,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp9 : (scan_matrix_row_prefix_update g matrix 1000000000 (initSt (g) ((0 : Int))) (0 : Int) (j + 1) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int))))))))) (default_edge_list (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int))))))) l_lowcost (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H18,H19,H20,H21,H25,H28,H29,H30,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp10 : (lowcost_sum_matches_state (initSt (g) ((0 : Int))) l_lowcost) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H18,H19,H20,H21,H25,H28,H29,H30,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp11 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H18,H19,H20,H21,H25,H28,H29,H30,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp12 : ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int)))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H18,H19,H20,H21,H25,H28,H29,H30,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(l_edge_parent),(s), ?_⟩
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor

private noncomputable def canonical_prim_adjacency_matrix_entail_wit_13_8_boot : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (u : Int) (v : Int) (row_ptr : Int) (j : Int) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : ((Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int)) = 1000000000)) (PreH2 : (j < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH11 : (src = (0 : Int))) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (prim_input_weight_bound n 1000000000)) (PreH15 : (PrimEnv g src)) (PreH16 : (INT_MIN <= min)) (PreH17 : (min <= INT_MAX)) (PreH18 : (1 <= i)) (PreH19 : (i < n)) (PreH20 : (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int))))) (PreH21 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) (PreH22 : (growing_subgraph_state g s)) (PreH23 : (visited_matches_state g s l_visited)) (PreH24 : ((state_vertex_count (s)) = i)) (PreH25 : (selected_edges_match_state g src s l_edge_parent0)) (PreH26 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000)) (PreH27 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex)) (PreH28 : (selected_parent_pair g s l_edge_parent0 minIndex u v)) (PreH29 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex)) (PreH30 : (growing_subgraph_state g s_after)) (PreH31 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH32 : ((state_vertex_count (s_after)) = (i + 1))) (PreH33 : (selected_edges_match_state g src s_after l_edge_parent0)) (PreH34 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH35 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH36 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH37 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH38 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH39 : ((0 : Int) <= j)) (PreH40 : (j <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))))) ,
  (naive_C_Rules.IntArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
|--
  EX l_visited_2 : (List Int), EX l_lowcost0_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_edge_parent0_2 : (List E), EX l_edge_parent_2 : (List E), EX s_2 : St, EX s_after_2 : St, EX u_2 : Int, EX v_2 : Int,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ (min = ((@Znth Int) (minIndex) (l_lowcost0_2) ((0 : Int)))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited_2) ” &&
  “ ((state_vertex_count (s_2)) = i) ” &&
  “ (selected_edges_match_state g src s_2 l_edge_parent0_2) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost0_2 l_edge_parent0_2 1000000000) ” &&
  “ (selected_parent_edge_is_min_cut_edge g s_2 l_edge_parent0_2 minIndex) ” &&
  “ (selected_parent_pair g s_2 l_edge_parent0_2 minIndex u_2 v_2) ” &&
  “ (selected_parent_add_to_mst g s_2 s_after_2 l_edge_parent0_2 minIndex) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ ((state_vertex_count (s_after_2)) = (i + 1)) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent0_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost0_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost0_2) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex (j + 1) l_lowcost0_2 l_edge_parent0_2 l_lowcost_2 l_edge_parent_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) ”
  &&  (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.IntArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited_2)))
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (u : Int) (v : Int) (j : Int) (i : Int) (minIndex : Int) (min : Int) ,
forall (PreH1 : ((Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int)) = 1000000000)) (PreH2 : (j < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH11 : (src = (0 : Int))) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (prim_input_weight_bound n 1000000000)) (PreH15 : (PrimEnv g src)) (PreH16 : (INT_MIN <= min)) (PreH17 : (min <= INT_MAX)) (PreH18 : (1 <= i)) (PreH19 : (i < n)) (PreH20 : (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int))))) (PreH21 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) (PreH22 : (growing_subgraph_state g s)) (PreH23 : (visited_matches_state g s l_visited)) (PreH24 : ((state_vertex_count (s)) = i)) (PreH25 : (selected_edges_match_state g src s l_edge_parent0)) (PreH26 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000)) (PreH27 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex)) (PreH28 : (selected_parent_pair g s l_edge_parent0 minIndex u v)) (PreH29 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex)) (PreH30 : (growing_subgraph_state g s_after)) (PreH31 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH32 : ((state_vertex_count (s_after)) = (i + 1))) (PreH33 : (selected_edges_match_state g src s_after l_edge_parent0)) (PreH34 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH35 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH36 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH37 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH38 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH39 : ((0 : Int) <= j)) (PreH40 : (j <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))))) ,
  TT && emp 
|--
  EX l_edge_parent0_2 : (List E), EX l_edge_parent_2 : (List E), EX s_2 : St, EX s_after_2 : St, EX u_2 : Int, EX v_2 : Int,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) ((state_vertex_count (s)))) X) ” &&
  “ (selected_edges_match_state g (0 : Int) s l_edge_parent0_2) ” &&
  “ (lowcost_parent_match g s l_lowcost0 l_edge_parent0_2 1000000000) ” &&
  “ (selected_parent_edge_is_min_cut_edge g s l_edge_parent0_2 minIndex) ” &&
  “ (selected_parent_pair g s l_edge_parent0_2 minIndex u_2 v_2) ” &&
  “ (selected_parent_add_to_mst g s s_after_2 l_edge_parent0_2 minIndex) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) (minIndex) (1) (l_visited))) ” &&
  “ ((state_vertex_count (s_after_2)) = ((state_vertex_count (s)) + 1)) ” &&
  “ (selected_edges_match_state g (0 : Int) s_after_2 l_edge_parent0_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost0) ” &&
  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex (j + 1) l_lowcost0 l_edge_parent0_2 l_lowcost l_edge_parent_2) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) ”
  &&  emp
)

theorem proof_of_prim_adjacency_matrix_entail_wit_13_8_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_goal.prim_adjacency_matrix_entail_wit_13_8_boot := by
  change canonical_prim_adjacency_matrix_entail_wit_13_8_boot
  unfold canonical_prim_adjacency_matrix_entail_wit_13_8_boot
  right
  intro matrix g src X n l_visited l_lowcost0 l_lowcost l_edge_parent0 l_edge_parent s s_after u v j i minIndex min H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40
  intro heap hh
  have hm:adjacency_matrix_model n matrix g 1000000000:=H10
  have hrow:=hm.1.2 minIndex (by omega)
  have hvj:=adjacency_matrix_vertex_in_graph n matrix g 1000000000 j hm (by omega)
  have hvmin:=adjacency_matrix_vertex_in_graph n matrix g 1000000000 minIndex hm (by omega)
  have hminlen:=H26.1 minIndex hvmin
  have hminval:=H35 minIndex hminlen.1
  have hstep:=scan_one_matrix_neighbor_update_skip g matrix 1000000000 s_after minIndex j l_lowcost l_edge_parent (Or.inr (Or.inl H1))
  have hscan:=scan_matrix_row_prefix_update_snoc g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent (l_lowcost) (l_edge_parent) (by omega) H36 hstep
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (((@replace_Znth Int) (minIndex) (1) (l_visited)) = ((@replace_Znth Int) (minIndex) (1) ((l_visited)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H20,H24,H32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H20,H24,H32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H20,H24,H32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : (((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int))) = ((@Znth Int) (minIndex) ((l_lowcost0)) ((0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H20,H24,H32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((s_after))) (Prim2_loop (g) ((state_vertex_count (s)))) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H20,H24,H32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : (growing_subgraph_state g (s)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H20,H24,H32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : (visited_matches_state g (s) (l_visited)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H20,H24,H32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : ((state_vertex_count ((s))) = (state_vertex_count (s))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H20,H24,H32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp8 : (selected_edges_match_state g (0 : Int) (s) (l_edge_parent0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H20,H24,H32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp9 : (lowcost_parent_match g (s) (l_lowcost0) (l_edge_parent0) 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H20,H24,H32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp10 : (selected_parent_edge_is_min_cut_edge g (s) (l_edge_parent0) minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H20,H24,H32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp11 : (selected_parent_pair g (s) (l_edge_parent0) minIndex (u) (v)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H20,H24,H32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp12 : (selected_parent_add_to_mst g (s) (s_after) (l_edge_parent0) minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H20,H24,H32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp13 : (growing_subgraph_state g (s_after)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H20,H24,H32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp14 : (visited_matches_state g (s_after) ((@replace_Znth Int) (minIndex) (1) ((l_visited)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H20,H24,H32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp15 : ((state_vertex_count ((s_after))) = ((state_vertex_count (s)) + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H20,H24,H32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp16 : (selected_edges_match_state g (0 : Int) (s_after) (l_edge_parent0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H20,H24,H32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp17 : (lowcost_sum_matches_state (s_after) (l_lowcost0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H20,H24,H32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp18 : (lowcost_values_in_range 1000000000 (l_lowcost0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H20,H24,H32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp19 : (scan_matrix_row_prefix_update g matrix 1000000000 (s_after) minIndex (j + 1) (l_lowcost0) (l_edge_parent0) l_lowcost (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H20,H24,H32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp20 : (lowcost_sum_matches_state (s_after) l_lowcost) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H20,H24,H32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp21 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H20,H24,H32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp22 : ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H9,H11,H20,H24,H32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(l_edge_parent0),(l_edge_parent),(s),(s_after),(u),(v), ?_⟩
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor

private noncomputable def canonical_prim_adjacency_matrix_entail_wit_14_1_boot : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (row_ptr : Int) (j : Int) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < n)) (PreH6 : ((0 : Int) <= minIndex)) (PreH7 : (minIndex < n)) (PreH8 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n)) (PreH9 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH10 : (src = (0 : Int))) (PreH11 : (2 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (prim_input_weight_bound n 1000000000)) (PreH14 : (PrimEnv g src)) (PreH15 : (INT_MIN <= min)) (PreH16 : (min <= INT_MAX)) (PreH17 : (i = (0 : Int))) (PreH18 : (minIndex = (0 : Int))) (PreH19 : (min = (0 : Int))) (PreH20 : (s_after = (initSt (g) (src)))) (PreH21 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) ((0 : Int))) X)) (PreH22 : (growing_subgraph_state g s_after)) (PreH23 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH24 : ((state_vertex_count (s_after)) = 1)) (PreH25 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH26 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH27 : (l_lowcost0 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH28 : (l_edge_parent0 = (default_edge_list (n)))) (PreH29 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) (PreH30 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH31 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH32 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH33 : ((0 : Int) <= j)) (PreH34 : (j <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))))) ,
  ((( &( "j" ) )) # Int |-> (j))
  ** (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.IntArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
|--
  EX l_visited_2 : (List Int), EX l_lowcost0_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_edge_parent0_2 : (List E), EX l_edge_parent_2 : (List E), EX s_after_2 : St,
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (i = (0 : Int)) ” &&
  “ (minIndex = (0 : Int)) ” &&
  “ ((i = (0 : Int)) -> (min = (0 : Int))) ” &&
  “ (((1 <= i) ∧ (i < n)) -> (min = ((@Znth Int) (minIndex) (l_lowcost0_2) ((0 : Int))))) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ ((state_vertex_count (s_after_2)) = (i + 1)) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2) ” &&
  “ (scan_matrix_row_full_update n g matrix 1000000000 s_after_2 minIndex l_lowcost0_2 l_edge_parent0_2 l_lowcost_2 l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s_after_2 l_lowcost_2 l_edge_parent_2 1000000000) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X) ”
  &&  ((( &( "j" ) )) # Int |-> (n))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited_2)))
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (row_ptr : Int) (j : Int) (i : Int) (minIndex : Int) (min : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < n)) (PreH6 : ((0 : Int) <= minIndex)) (PreH7 : (minIndex < n)) (PreH8 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n)) (PreH9 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH10 : (src = (0 : Int))) (PreH11 : (2 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (prim_input_weight_bound n 1000000000)) (PreH14 : (PrimEnv g src)) (PreH15 : (INT_MIN <= min)) (PreH16 : (min <= INT_MAX)) (PreH17 : (i = (0 : Int))) (PreH18 : (minIndex = (0 : Int))) (PreH19 : (min = (0 : Int))) (PreH20 : (s_after = (initSt (g) (src)))) (PreH21 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) ((0 : Int))) X)) (PreH22 : (growing_subgraph_state g s_after)) (PreH23 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH24 : ((state_vertex_count (s_after)) = 1)) (PreH25 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH26 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH27 : (l_lowcost0 = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))) (PreH28 : (l_edge_parent0 = (default_edge_list (n)))) (PreH29 : (l_visited = ((@repeat_Z Int) ((0 : Int)) (n)))) (PreH30 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH31 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH32 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH33 : ((0 : Int) <= j)) (PreH34 : (j <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))))) ,
  (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.IntArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
|--
  EX l_visited_2 : (List Int), EX l_lowcost0_2 : (List Int), EX l_edge_parent0_2 : (List E), EX l_edge_parent_2 : (List E), EX s_after_2 : St,
  “ (((@replace_Znth Int) (minIndex) (1) (l_visited)) = ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ (j = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (i = (0 : Int)) ” &&
  “ (minIndex = (0 : Int)) ” &&
  “ ((i = (0 : Int)) -> (min = (0 : Int))) ” &&
  “ (((1 <= i) ∧ (i < n)) -> (min = ((@Znth Int) (minIndex) (l_lowcost0_2) ((0 : Int))))) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ ((state_vertex_count (s_after_2)) = (i + 1)) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2) ” &&
  “ (scan_matrix_row_full_update n g matrix 1000000000 s_after_2 minIndex l_lowcost0_2 l_edge_parent0_2 l_lowcost l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s_after_2 l_lowcost l_edge_parent_2 1000000000) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
)

theorem proof_of_prim_adjacency_matrix_entail_wit_14_1_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_goal.prim_adjacency_matrix_entail_wit_14_1_boot := by
  change canonical_prim_adjacency_matrix_entail_wit_14_1_boot
  unfold canonical_prim_adjacency_matrix_entail_wit_14_1_boot
  right
  intro matrix g src X n graph l_visited l_lowcost0 l_lowcost l_edge_parent0 l_edge_parent s s_after row_ptr j i minIndex min H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hm:adjacency_matrix_model n matrix g 1000000000:=H9
  have hj:j=n:=by omega
  have hfull:scan_matrix_row_full_update n g matrix 1000000000 s_after minIndex l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent:=by
    simpa only[hj] using H30
  have hinit:scan_matrix_row_full_update n g matrix 1000000000 (initSt g src) src (replace_Znth src 0 (repeat_Z 1000000000 n)) (default_edge_list n) l_lowcost l_edge_parent:=by
    simpa only[H10,H18,H20,H27,H28] using hfull
  have hmatch:=scan_matrix_row_full_update_lowcost_parent_match_init n matrix g 1000000000 src l_lowcost l_edge_parent hm H10 H11 hinit
  have hselected0:selected_edges_match_state g src s_after l_edge_parent0:=by rw[H20];exact initSt_selected_edges_match_state g src l_edge_parent0
  have hcostlen:Zlength l_lowcost0=n:=by
    rw[H27,Zlength_replace_Znth]
    simp only[repeat_Z,Zlength,List.length_replicate,Int.ofNat_eq_coe];omega
  have hparentlen:Zlength l_edge_parent0=n:=by
    rw[H28]
    simp only[default_edge_list,Zlength,List.length_replicate,Int.ofNat_eq_coe];omega
  have hb:∀v,v∈g.graph_vertices → (0≤v ∧ v<Zlength l_lowcost0) ∧ (0≤v ∧ v<Zlength l_edge_parent0):=by
    intro v hv
    rw[hcostlen,hparentlen]
    have h:=adjacency_matrix_vertex_bounds n matrix g 1000000000 v hm hv
    exact ⟨h,h⟩
  have hselected:=scan_matrix_row_update_selected_edges_match_state g matrix 1000000000 src s_after minIndex (SumLib.Zrange 0 n) l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent hselected0 hb (fun v hv=>(hm.2.1 v).mpr hv) hfull
  have hsp_core:
    (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.IntArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
    |-- (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix) := by
    sep_apply (naive_C_Rules.IntPtrArray2.missing_i_merge_to_full graph minIndex n row_ptr matrix (Znth minIndex matrix []) (by omega))
    simp only[replace_Znth_Znth]
    unfold GraphMatrixPtr.store_graph
    entailer!
  have hsp :
    (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.IntArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
    |-- (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix) := by
    sep_apply hsp_core
    entailer!
  have hp0 : (((@replace_Znth Int) (minIndex) (1) (l_visited)) = ((@replace_Znth Int) (minIndex) (1) ((l_visited)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H17,H18,H19,H20,H24,H27,H28,H29] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : (j = n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H17,H18,H19,H20,H24,H27,H28,H29] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H17,H18,H19,H20,H24,H27,H28,H29] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H17,H18,H19,H20,H24,H27,H28,H29] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : ((0 : Int) <= minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H17,H18,H19,H20,H24,H27,H28,H29] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : (minIndex < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H17,H18,H19,H20,H24,H27,H28,H29] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : (src = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H17,H18,H19,H20,H24,H27,H28,H29] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : (2 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H17,H18,H19,H20,H24,H27,H28,H29] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp8 : (n < INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H17,H18,H19,H20,H24,H27,H28,H29] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp9 : (prim_input_weight_bound n 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H17,H18,H19,H20,H24,H27,H28,H29] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp10 : (PrimEnv g src) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H17,H18,H19,H20,H24,H27,H28,H29] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp11 : (i = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H17,H18,H19,H20,H24,H27,H28,H29] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp12 : (minIndex = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H17,H18,H19,H20,H24,H27,H28,H29] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp13 : ((i = (0 : Int)) -> (min = (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H17,H18,H19,H20,H24,H27,H28,H29] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp14 : (((1 <= i) ∧ (i < n)) -> (min = ((@Znth Int) (minIndex) ((l_lowcost0)) ((0 : Int))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H17,H18,H19,H20,H24,H27,H28,H29] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp15 : (INT_MIN <= min) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H17,H18,H19,H20,H24,H27,H28,H29] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp16 : (min <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H17,H18,H19,H20,H24,H27,H28,H29] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp17 : (growing_subgraph_state g (s_after)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H17,H18,H19,H20,H24,H27,H28,H29] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp18 : (visited_matches_state g (s_after) ((@replace_Znth Int) (minIndex) (1) ((l_visited)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H17,H18,H19,H20,H24,H27,H28,H29] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp19 : ((state_vertex_count ((s_after))) = (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H17,H18,H19,H20,H24,H27,H28,H29] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp20 : (selected_edges_match_state g src (s_after) (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H17,H18,H19,H20,H24,H27,H28,H29] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp21 : (scan_matrix_row_full_update n g matrix 1000000000 (s_after) minIndex (l_lowcost0) (l_edge_parent0) l_lowcost (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H17,H18,H19,H20,H24,H27,H28,H29] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp22 : (lowcost_parent_match g (s_after) l_lowcost (l_edge_parent) 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H17,H18,H19,H20,H24,H27,H28,H29] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp23 : (lowcost_sum_matches_state (s_after) l_lowcost) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H17,H18,H19,H20,H24,H27,H28,H29] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp24 : (lowcost_values_in_range 1000000000 l_lowcost) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H17,H18,H19,H20,H24,H27,H28,H29] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp25 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((s_after))) (Prim2_loop (g) (i)) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H17,H18,H19,H20,H24,H27,H28,H29] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(l_visited),(l_lowcost0),(l_edge_parent0),(l_edge_parent),(s_after), ?_⟩
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor

private noncomputable def canonical_prim_adjacency_matrix_entail_wit_14_2_boot : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (u : Int) (v : Int) (row_ptr : Int) (j : Int) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < n)) (PreH6 : ((0 : Int) <= minIndex)) (PreH7 : (minIndex < n)) (PreH8 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n)) (PreH9 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH10 : (src = (0 : Int))) (PreH11 : (2 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (prim_input_weight_bound n 1000000000)) (PreH14 : (PrimEnv g src)) (PreH15 : (INT_MIN <= min)) (PreH16 : (min <= INT_MAX)) (PreH17 : (1 <= i)) (PreH18 : (i < n)) (PreH19 : (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int))))) (PreH20 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) (PreH21 : (growing_subgraph_state g s)) (PreH22 : (visited_matches_state g s l_visited)) (PreH23 : ((state_vertex_count (s)) = i)) (PreH24 : (selected_edges_match_state g src s l_edge_parent0)) (PreH25 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000)) (PreH26 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex)) (PreH27 : (selected_parent_pair g s l_edge_parent0 minIndex u v)) (PreH28 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex)) (PreH29 : (growing_subgraph_state g s_after)) (PreH30 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH31 : ((state_vertex_count (s_after)) = (i + 1))) (PreH32 : (selected_edges_match_state g src s_after l_edge_parent0)) (PreH33 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH34 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH35 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH36 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH37 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH38 : ((0 : Int) <= j)) (PreH39 : (j <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))))) ,
  ((( &( "j" ) )) # Int |-> (j))
  ** (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.IntArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
|--
  EX l_visited_2 : (List Int), EX l_lowcost0_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_edge_parent0_2 : (List E), EX l_edge_parent_2 : (List E), EX s_after_2 : St,
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((i = (0 : Int)) -> (min = (0 : Int))) ” &&
  “ (((1 <= i) ∧ (i < n)) -> (min = ((@Znth Int) (minIndex) (l_lowcost0_2) ((0 : Int))))) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ ((state_vertex_count (s_after_2)) = (i + 1)) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2) ” &&
  “ (scan_matrix_row_full_update n g matrix 1000000000 s_after_2 minIndex l_lowcost0_2 l_edge_parent0_2 l_lowcost_2 l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s_after_2 l_lowcost_2 l_edge_parent_2 1000000000) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X) ”
  &&  ((( &( "j" ) )) # Int |-> (n))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited_2)))
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s : St) (s_after : St) (u : Int) (v : Int) (row_ptr : Int) (j : Int) (i : Int) (minIndex : Int) (min : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < n)) (PreH6 : ((0 : Int) <= minIndex)) (PreH7 : (minIndex < n)) (PreH8 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n)) (PreH9 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix)) (PreH10 : (src = (0 : Int))) (PreH11 : (2 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (prim_input_weight_bound n 1000000000)) (PreH14 : (PrimEnv g src)) (PreH15 : (INT_MIN <= min)) (PreH16 : (min <= INT_MAX)) (PreH17 : (1 <= i)) (PreH18 : (i < n)) (PreH19 : (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int))))) (PreH20 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) (PreH21 : (growing_subgraph_state g s)) (PreH22 : (visited_matches_state g s l_visited)) (PreH23 : ((state_vertex_count (s)) = i)) (PreH24 : (selected_edges_match_state g src s l_edge_parent0)) (PreH25 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000)) (PreH26 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex)) (PreH27 : (selected_parent_pair g s l_edge_parent0 minIndex u v)) (PreH28 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex)) (PreH29 : (growing_subgraph_state g s_after)) (PreH30 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH31 : ((state_vertex_count (s_after)) = (i + 1))) (PreH32 : (selected_edges_match_state g src s_after l_edge_parent0)) (PreH33 : (lowcost_sum_matches_state s_after l_lowcost0)) (PreH34 : (lowcost_values_in_range 1000000000 l_lowcost0)) (PreH35 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH36 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH37 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH38 : ((0 : Int) <= j)) (PreH39 : (j <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))))) ,
  (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.IntArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
|--
  EX l_visited_2 : (List Int), EX l_lowcost0_2 : (List Int), EX l_edge_parent0_2 : (List E), EX l_edge_parent_2 : (List E), EX s_after_2 : St,
  “ (((@replace_Znth Int) (minIndex) (1) (l_visited)) = ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ (j = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((i = (0 : Int)) -> (min = (0 : Int))) ” &&
  “ (((1 <= i) ∧ (i < n)) -> (min = ((@Znth Int) (minIndex) (l_lowcost0_2) ((0 : Int))))) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ ((state_vertex_count (s_after_2)) = (i + 1)) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2) ” &&
  “ (scan_matrix_row_full_update n g matrix 1000000000 s_after_2 minIndex l_lowcost0_2 l_edge_parent0_2 l_lowcost l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s_after_2 l_lowcost l_edge_parent_2 1000000000) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
)

theorem proof_of_prim_adjacency_matrix_entail_wit_14_2_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_goal.prim_adjacency_matrix_entail_wit_14_2_boot := by
  change canonical_prim_adjacency_matrix_entail_wit_14_2_boot
  unfold canonical_prim_adjacency_matrix_entail_wit_14_2_boot
  right
  intro matrix g src X n graph l_visited l_lowcost0 l_lowcost l_edge_parent0 l_edge_parent s s_after u v row_ptr j i minIndex min H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hm:adjacency_matrix_model n matrix g 1000000000:=H9
  have hj:j=n:=by omega
  have hfull:scan_matrix_row_full_update n g matrix 1000000000 s_after minIndex l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent:=by
    simpa only[hj] using H35
  have hmatch:=scan_matrix_row_full_update_lowcost_parent_match_after_add n matrix g 1000000000 s s_after l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent minIndex hm H25 H28 hfull
  have hselected0:=H32
  have hb:=H25.1
  have hselected:=scan_matrix_row_update_selected_edges_match_state g matrix 1000000000 src s_after minIndex (SumLib.Zrange 0 n) l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent hselected0 hb (fun v hv=>(hm.2.1 v).mpr hv) hfull
  have hsp_core:
    (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.IntArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
    |-- (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix) := by
    sep_apply (naive_C_Rules.IntPtrArray2.missing_i_merge_to_full graph minIndex n row_ptr matrix (Znth minIndex matrix []) (by omega))
    simp only[replace_Znth_Znth]
    unfold GraphMatrixPtr.store_graph
    entailer!
  have hsp :
    (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.IntArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
    |-- (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix) := by
    sep_apply hsp_core
    entailer!
  have hp0 : (((@replace_Znth Int) (minIndex) (1) (l_visited)) = ((@replace_Znth Int) (minIndex) (1) ((l_visited)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H19,H23,H31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : (j = n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H19,H23,H31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H19,H23,H31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H19,H23,H31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : ((0 : Int) <= minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H19,H23,H31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : (minIndex < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H19,H23,H31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : (src = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H19,H23,H31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : (2 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H19,H23,H31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp8 : (n < INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H19,H23,H31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp9 : (prim_input_weight_bound n 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H19,H23,H31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp10 : (PrimEnv g src) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H19,H23,H31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp11 : (1 <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H19,H23,H31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp12 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H19,H23,H31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp13 : ((i = (0 : Int)) -> (min = (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H19,H23,H31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp14 : (((1 <= i) ∧ (i < n)) -> (min = ((@Znth Int) (minIndex) ((l_lowcost0)) ((0 : Int))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H19,H23,H31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp15 : (INT_MIN <= min) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H19,H23,H31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp16 : (min <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H19,H23,H31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp17 : (growing_subgraph_state g (s_after)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H19,H23,H31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp18 : (visited_matches_state g (s_after) ((@replace_Znth Int) (minIndex) (1) ((l_visited)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H19,H23,H31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp19 : ((state_vertex_count ((s_after))) = (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H19,H23,H31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp20 : (selected_edges_match_state g src (s_after) (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H19,H23,H31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp21 : (scan_matrix_row_full_update n g matrix 1000000000 (s_after) minIndex (l_lowcost0) (l_edge_parent0) l_lowcost (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H19,H23,H31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp22 : (lowcost_parent_match g (s_after) l_lowcost (l_edge_parent) 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H19,H23,H31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp23 : (lowcost_sum_matches_state (s_after) l_lowcost) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H19,H23,H31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp24 : (lowcost_values_in_range 1000000000 l_lowcost) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H19,H23,H31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp25 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((s_after))) (Prim2_loop (g) (i)) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H8,H10,H19,H23,H31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(l_visited),(l_lowcost0),(l_edge_parent0),(l_edge_parent),(s_after), ?_⟩
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor

private noncomputable def canonical_prim_adjacency_matrix_entail_wit_15_1_boot : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s_after : St) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (src = (0 : Int))) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : (i = (0 : Int))) (PreH11 : (minIndex = (0 : Int))) (PreH12 : ((i = (0 : Int)) -> (min = (0 : Int)))) (PreH13 : (((1 <= i) ∧ (i < n)) -> (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int)))))) (PreH14 : (INT_MIN <= min)) (PreH15 : (min <= INT_MAX)) (PreH16 : (growing_subgraph_state g s_after)) (PreH17 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH18 : ((state_vertex_count (s_after)) = (i + 1))) (PreH19 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH20 : (scan_matrix_row_full_update n g matrix 1000000000 s_after minIndex l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH21 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000)) (PreH22 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH23 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH24 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) ,
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
|--
  EX l_visited_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_after_2 : St,
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (i = (0 : Int)) ” &&
  “ (minIndex = (0 : Int)) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 l_visited_2) ” &&
  “ ((state_vertex_count (s_after_2)) = (i + 1)) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s_after_2 l_lowcost_2 l_edge_parent_2 1000000000) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited_2)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s_after : St) (i : Int) (minIndex : Int) (min : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (src = (0 : Int))) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : (i = (0 : Int))) (PreH11 : (minIndex = (0 : Int))) (PreH12 : ((i = (0 : Int)) -> (min = (0 : Int)))) (PreH13 : (((1 <= i) ∧ (i < n)) -> (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int)))))) (PreH14 : (INT_MIN <= min)) (PreH15 : (min <= INT_MAX)) (PreH16 : (growing_subgraph_state g s_after)) (PreH17 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH18 : ((state_vertex_count (s_after)) = (i + 1))) (PreH19 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH20 : (scan_matrix_row_full_update n g matrix 1000000000 s_after minIndex l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH21 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000)) (PreH22 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH23 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH24 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) ,
  TT && emp 
|--
  EX l_edge_parent_2 : (List E), EX s_after_2 : St,
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) ((0 : Int)) (1) (l_visited))) ” &&
  “ ((state_vertex_count (s_after_2)) = ((0 : Int) + 1)) ” &&
  “ (selected_edges_match_state g (0 : Int) s_after_2 l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s_after_2 l_lowcost l_edge_parent_2 1000000000) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) ((0 : Int))) X) ”
  &&  emp
)

theorem proof_of_prim_adjacency_matrix_entail_wit_15_1_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_goal.prim_adjacency_matrix_entail_wit_15_1_boot := by
  change canonical_prim_adjacency_matrix_entail_wit_15_1_boot
  unfold canonical_prim_adjacency_matrix_entail_wit_15_1_boot
  right
  intro matrix g src X n l_visited l_lowcost0 l_lowcost l_edge_parent0 l_edge_parent s_after i minIndex min H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24
  intro heap hh
  have hsp:
    TT && emp
    |-- emp := by
    try simp only[H5,H10,H11,H18]
    exact fun _ h=>h.2
  have hp0 : (growing_subgraph_state g (s_after)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H10,H11,H18] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : (visited_matches_state g (s_after) ((@replace_Znth Int) ((0 : Int)) (1) (l_visited))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H10,H11,H18] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : ((state_vertex_count ((s_after))) = ((0 : Int) + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H10,H11,H18] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : (selected_edges_match_state g (0 : Int) (s_after) (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H10,H11,H18] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : (lowcost_parent_match g (s_after) l_lowcost (l_edge_parent) 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H10,H11,H18] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : (lowcost_sum_matches_state (s_after) l_lowcost) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H10,H11,H18] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((s_after))) (Prim2_loop (g) ((0 : Int))) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H10,H11,H18] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(l_edge_parent),(s_after), ?_⟩
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor

private noncomputable def canonical_prim_adjacency_matrix_entail_wit_15_2_boot : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s_after : St) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (src = (0 : Int))) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : (1 <= i)) (PreH11 : (i < n)) (PreH12 : ((i = (0 : Int)) -> (min = (0 : Int)))) (PreH13 : (((1 <= i) ∧ (i < n)) -> (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int)))))) (PreH14 : (INT_MIN <= min)) (PreH15 : (min <= INT_MAX)) (PreH16 : (growing_subgraph_state g s_after)) (PreH17 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH18 : ((state_vertex_count (s_after)) = (i + 1))) (PreH19 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH20 : (scan_matrix_row_full_update n g matrix 1000000000 s_after minIndex l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH21 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000)) (PreH22 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH23 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH24 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) ,
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
|--
  EX l_visited_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_after_2 : St,
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 l_visited_2) ” &&
  “ ((state_vertex_count (s_after_2)) = (i + 1)) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s_after_2 l_lowcost_2 l_edge_parent_2 1000000000) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited_2)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
) ∨
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (l_visited : (List Int)) (l_lowcost0 : (List Int)) (l_lowcost : (List Int)) (l_edge_parent0 : (List E)) (l_edge_parent : (List E)) (s_after : St) (i : Int) (minIndex : Int) (min : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (src = (0 : Int))) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : (1 <= i)) (PreH11 : (i < n)) (PreH12 : ((i = (0 : Int)) -> (min = (0 : Int)))) (PreH13 : (((1 <= i) ∧ (i < n)) -> (min = ((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int)))))) (PreH14 : (INT_MIN <= min)) (PreH15 : (min <= INT_MAX)) (PreH16 : (growing_subgraph_state g s_after)) (PreH17 : (visited_matches_state g s_after ((@replace_Znth Int) (minIndex) (1) (l_visited)))) (PreH18 : ((state_vertex_count (s_after)) = (i + 1))) (PreH19 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH20 : (scan_matrix_row_full_update n g matrix 1000000000 s_after minIndex l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent)) (PreH21 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000)) (PreH22 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH23 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH24 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) ,
  TT && emp 
|--
  EX l_edge_parent_2 : (List E), EX s_after_2 : St,
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) (minIndex) (1) (l_visited))) ” &&
  “ ((state_vertex_count (s_after_2)) = (i + 1)) ” &&
  “ (selected_edges_match_state g (0 : Int) s_after_2 l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s_after_2 l_lowcost l_edge_parent_2 1000000000) ” &&
  “ (lowcost_sum_matches_state s_after_2 l_lowcost) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X) ”
  &&  emp
)

theorem proof_of_prim_adjacency_matrix_entail_wit_15_2_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_goal.prim_adjacency_matrix_entail_wit_15_2_boot := by
  change canonical_prim_adjacency_matrix_entail_wit_15_2_boot
  unfold canonical_prim_adjacency_matrix_entail_wit_15_2_boot
  right
  intro matrix g src X n l_visited l_lowcost0 l_lowcost l_edge_parent0 l_edge_parent s_after i minIndex min H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24
  intro heap hh
  have hsp:
    TT && emp
    |-- emp := by
    try simp only[H5,H18]
    exact fun _ h=>h.2
  have hp0 : (growing_subgraph_state g (s_after)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H18] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : (visited_matches_state g (s_after) ((@replace_Znth Int) (minIndex) (1) (l_visited))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H18] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : ((state_vertex_count ((s_after))) = (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H18] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : (selected_edges_match_state g (0 : Int) (s_after) (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H18] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : (lowcost_parent_match g (s_after) l_lowcost (l_edge_parent) 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H18] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : (lowcost_sum_matches_state (s_after) l_lowcost) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H18] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((s_after))) (Prim2_loop (g) (i)) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H18] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(l_edge_parent),(s_after), ?_⟩
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor

private noncomputable def canonical_prim_adjacency_matrix_entail_wit_16_1_running : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_edge_parent : (List E)) (s_after : St) (i : Int) (minIndex : Int) (min : Int) (l_visited_2 : (List Int)) (l_lowcost_2 : (List Int)) (l_edge_parent_2 : (List E)) (s : St) (i_2 : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : (i_2 < n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000)) (PreH8 : (PrimEnv g src)) (PreH9 : (growing_subgraph_state g s)) (PreH10 : (visited_matches_state g s l_visited_2)) (PreH11 : ((state_vertex_count (s)) = i_2)) (PreH12 : (selected_edges_match_state g src s l_edge_parent_2)) (PreH13 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000)) (PreH14 : (lowcost_sum_matches_state s l_lowcost_2)) (PreH15 : (lowcost_values_in_range 1000000000 l_lowcost_2)) (PreH16 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000))) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1))) X)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < n)) (PreH20 : ((0 : Int) <= minIndex)) (PreH21 : (minIndex < n)) (PreH22 : (1 <= i)) (PreH23 : (i < n)) (PreH24 : (src = (0 : Int))) (PreH25 : (2 <= n)) (PreH26 : (n < INT_MAX)) (PreH27 : (prim_input_weight_bound n 1000000000)) (PreH28 : (PrimEnv g src)) (PreH29 : (INT_MIN <= min)) (PreH30 : (min <= INT_MAX)) (PreH31 : (growing_subgraph_state g s_after)) (PreH32 : (visited_matches_state g s_after l_visited)) (PreH33 : ((state_vertex_count (s_after)) = (i + 1))) (PreH34 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH35 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000)) (PreH36 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH37 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited_2)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
|--
  EX l_visited_3 : (List Int), EX l_lowcost_3 : (List Int), EX l_edge_parent_3 : (List E), EX s_2 : St,
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= 1000000000) ” &&
  “ (1000000000 <= INT_MAX) ” &&
  “ (1 <= i_2) ” &&
  “ (i_2 < n) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_2)) (Prim2_loop (g) ((i_2 - 1))) X) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited_3) ” &&
  “ ((state_vertex_count (s_2)) = i_2) ” &&
  “ (selected_edges_match_state g src s_2 l_edge_parent_3) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost_3 l_edge_parent_3 1000000000) ” &&
  “ (lowcost_sum_matches_state s_2 l_lowcost_3) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_3) ” &&
  “ ((i_2 < n) -> (candidate_vertex_exists_in_range n g s_2 l_lowcost_3 l_edge_parent_3 1000000000)) ” &&
  “ (min_vertex_in_range g s_2 (0 : Int) 1000000000 (-1) l_lowcost_3 l_edge_parent_3) ” &&
  “ (((-1) = (-1)) -> (1000000000 = 1000000000)) ” &&
  “ (((-1) ≠ (-1)) -> (1000000000 = ((@Znth Int) ((-1)) (l_lowcost_3) ((0 : Int))))) ” &&
  “ (((-1) ≠ (-1)) -> (((0 : Int) <= (-1)) ∧ ((-1) < (0 : Int)))) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited_3)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_3)
) ∨
(
forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_edge_parent : (List E)) (s_after : St) (i : Int) (minIndex : Int) (min : Int) (l_visited_2 : (List Int)) (l_lowcost_2 : (List Int)) (l_edge_parent_2 : (List E)) (s : St) (i_2 : Int) ,
forall (PreH1 : (i_2 < n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000)) (PreH8 : (PrimEnv g src)) (PreH9 : (growing_subgraph_state g s)) (PreH10 : (visited_matches_state g s l_visited_2)) (PreH11 : ((state_vertex_count (s)) = i_2)) (PreH12 : (selected_edges_match_state g src s l_edge_parent_2)) (PreH13 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000)) (PreH14 : (lowcost_sum_matches_state s l_lowcost_2)) (PreH15 : (lowcost_values_in_range 1000000000 l_lowcost_2)) (PreH16 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000))) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1))) X)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < n)) (PreH20 : ((0 : Int) <= minIndex)) (PreH21 : (minIndex < n)) (PreH22 : (1 <= i)) (PreH23 : (i < n)) (PreH24 : (src = (0 : Int))) (PreH25 : (2 <= n)) (PreH26 : (n < INT_MAX)) (PreH27 : (prim_input_weight_bound n 1000000000)) (PreH28 : (PrimEnv g src)) (PreH29 : (INT_MIN <= min)) (PreH30 : (min <= INT_MAX)) (PreH31 : (growing_subgraph_state g s_after)) (PreH32 : (visited_matches_state g s_after l_visited)) (PreH33 : ((state_vertex_count (s_after)) = (i + 1))) (PreH34 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH35 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000)) (PreH36 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH37 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  TT && emp 
|--
  EX l_edge_parent_3 : (List E), EX s_2 : St,
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (state_vertex_count (s))) ” &&
  “ (INT_MIN <= 1000000000) ” &&
  “ (1000000000 <= INT_MAX) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) (((state_vertex_count (s)) - 1))) X) ” &&
  “ (selected_edges_match_state g (0 : Int) s l_edge_parent_3) ” &&
  “ (lowcost_parent_match g s l_lowcost_2 l_edge_parent_3 1000000000) ” &&
  “ (((state_vertex_count (s)) < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_3 1000000000)) ” &&
  “ (min_vertex_in_range g s (0 : Int) 1000000000 (-1) l_lowcost_2 l_edge_parent_3) ” &&
  “ (((-1) = (-1)) -> (1000000000 = 1000000000)) ” &&
  “ (((-1) ≠ (-1)) -> (1000000000 = ((@Znth Int) ((-1)) (l_lowcost_2) ((0 : Int))))) ” &&
  “ (((-1) ≠ (-1)) -> (((0 : Int) <= (-1)) ∧ ((-1) < (0 : Int)))) ”
  &&  emp
)

theorem proof_of_prim_adjacency_matrix_entail_wit_16_1_running : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_goal.prim_adjacency_matrix_entail_wit_16_1_running := by
  change canonical_prim_adjacency_matrix_entail_wit_16_1_running
  unfold canonical_prim_adjacency_matrix_entail_wit_16_1_running
  right
  intro g src X n l_visited l_lowcost l_edge_parent s_after i minIndex min l_visited_2 l_lowcost_2 l_edge_parent_2 s i_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37
  intro heap hh
  have hmin:=min_vertex_in_range_empty g s 1000000000 l_lowcost_2 l_edge_parent_2
  have hsp:
    TT && emp
    |-- emp := by
    try simp only[H4,H11,H24,H33]
    exact fun _ h=>h.2
  have hp0 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : ((0 : Int) <= (state_vertex_count (s))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : (INT_MIN <= 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : (1000000000 <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((s))) (Prim2_loop (g) (((state_vertex_count (s)) - 1))) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : (growing_subgraph_state g (s)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : (visited_matches_state g (s) l_visited_2) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp8 : ((state_vertex_count ((s))) = (state_vertex_count (s))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp9 : (selected_edges_match_state g (0 : Int) (s) (l_edge_parent_2)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp10 : (lowcost_parent_match g (s) l_lowcost_2 (l_edge_parent_2) 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp11 : (lowcost_sum_matches_state (s) l_lowcost_2) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp12 : (((state_vertex_count (s)) < n) -> (candidate_vertex_exists_in_range n g (s) l_lowcost_2 (l_edge_parent_2) 1000000000)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp13 : (min_vertex_in_range g (s) (0 : Int) 1000000000 (-1) l_lowcost_2 (l_edge_parent_2)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp14 : (((-1) = (-1)) -> (1000000000 = 1000000000)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp15 : (((-1) ≠ (-1)) -> (1000000000 = ((@Znth Int) ((-1)) (l_lowcost_2) ((0 : Int))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp16 : (((-1) ≠ (-1)) -> (((0 : Int) <= (-1)) ∧ ((-1) < (0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(l_edge_parent_2),(s), ?_⟩
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor

private noncomputable def canonical_prim_adjacency_matrix_entail_wit_16_2_running : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_edge_parent : (List E)) (s_after : St) (i : Int) (minIndex : Int) (min : Int) (l_visited_2 : (List Int)) (l_lowcost_2 : (List Int)) (l_edge_parent_2 : (List E)) (s : St) (i_2 : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : (i_2 < n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000)) (PreH8 : (PrimEnv g src)) (PreH9 : (growing_subgraph_state g s)) (PreH10 : (visited_matches_state g s l_visited_2)) (PreH11 : ((state_vertex_count (s)) = i_2)) (PreH12 : (selected_edges_match_state g src s l_edge_parent_2)) (PreH13 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000)) (PreH14 : (lowcost_sum_matches_state s l_lowcost_2)) (PreH15 : (lowcost_values_in_range 1000000000 l_lowcost_2)) (PreH16 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000))) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1))) X)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < n)) (PreH20 : ((0 : Int) <= minIndex)) (PreH21 : (minIndex < n)) (PreH22 : (i = (0 : Int))) (PreH23 : (minIndex = (0 : Int))) (PreH24 : (src = (0 : Int))) (PreH25 : (2 <= n)) (PreH26 : (n < INT_MAX)) (PreH27 : (prim_input_weight_bound n 1000000000)) (PreH28 : (PrimEnv g src)) (PreH29 : (INT_MIN <= min)) (PreH30 : (min <= INT_MAX)) (PreH31 : (growing_subgraph_state g s_after)) (PreH32 : (visited_matches_state g s_after l_visited)) (PreH33 : ((state_vertex_count (s_after)) = (i + 1))) (PreH34 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH35 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000)) (PreH36 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH37 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited_2)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
|--
  EX l_visited_3 : (List Int), EX l_lowcost_3 : (List Int), EX l_edge_parent_3 : (List E), EX s_2 : St,
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= 1000000000) ” &&
  “ (1000000000 <= INT_MAX) ” &&
  “ (1 <= i_2) ” &&
  “ (i_2 < n) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_2)) (Prim2_loop (g) ((i_2 - 1))) X) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited_3) ” &&
  “ ((state_vertex_count (s_2)) = i_2) ” &&
  “ (selected_edges_match_state g src s_2 l_edge_parent_3) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost_3 l_edge_parent_3 1000000000) ” &&
  “ (lowcost_sum_matches_state s_2 l_lowcost_3) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_3) ” &&
  “ ((i_2 < n) -> (candidate_vertex_exists_in_range n g s_2 l_lowcost_3 l_edge_parent_3 1000000000)) ” &&
  “ (min_vertex_in_range g s_2 (0 : Int) 1000000000 (-1) l_lowcost_3 l_edge_parent_3) ” &&
  “ (((-1) = (-1)) -> (1000000000 = 1000000000)) ” &&
  “ (((-1) ≠ (-1)) -> (1000000000 = ((@Znth Int) ((-1)) (l_lowcost_3) ((0 : Int))))) ” &&
  “ (((-1) ≠ (-1)) -> (((0 : Int) <= (-1)) ∧ ((-1) < (0 : Int)))) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited_3)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_3)
) ∨
(
forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_edge_parent : (List E)) (s_after : St) (i : Int) (minIndex : Int) (min : Int) (l_visited_2 : (List Int)) (l_lowcost_2 : (List Int)) (l_edge_parent_2 : (List E)) (s : St) (i_2 : Int) ,
forall (PreH1 : (i_2 < n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000)) (PreH8 : (PrimEnv g src)) (PreH9 : (growing_subgraph_state g s)) (PreH10 : (visited_matches_state g s l_visited_2)) (PreH11 : ((state_vertex_count (s)) = i_2)) (PreH12 : (selected_edges_match_state g src s l_edge_parent_2)) (PreH13 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000)) (PreH14 : (lowcost_sum_matches_state s l_lowcost_2)) (PreH15 : (lowcost_values_in_range 1000000000 l_lowcost_2)) (PreH16 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000))) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1))) X)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < n)) (PreH20 : ((0 : Int) <= minIndex)) (PreH21 : (minIndex < n)) (PreH22 : (i = (0 : Int))) (PreH23 : (minIndex = (0 : Int))) (PreH24 : (src = (0 : Int))) (PreH25 : (2 <= n)) (PreH26 : (n < INT_MAX)) (PreH27 : (prim_input_weight_bound n 1000000000)) (PreH28 : (PrimEnv g src)) (PreH29 : (INT_MIN <= min)) (PreH30 : (min <= INT_MAX)) (PreH31 : (growing_subgraph_state g s_after)) (PreH32 : (visited_matches_state g s_after l_visited)) (PreH33 : ((state_vertex_count (s_after)) = (i + 1))) (PreH34 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH35 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000)) (PreH36 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH37 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  TT && emp 
|--
  EX l_edge_parent_3 : (List E), EX s_2 : St,
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (state_vertex_count (s))) ” &&
  “ (INT_MIN <= 1000000000) ” &&
  “ (1000000000 <= INT_MAX) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) (((state_vertex_count (s)) - 1))) X) ” &&
  “ (selected_edges_match_state g (0 : Int) s l_edge_parent_3) ” &&
  “ (lowcost_parent_match g s l_lowcost_2 l_edge_parent_3 1000000000) ” &&
  “ (((state_vertex_count (s)) < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_3 1000000000)) ” &&
  “ (min_vertex_in_range g s (0 : Int) 1000000000 (-1) l_lowcost_2 l_edge_parent_3) ” &&
  “ (((-1) = (-1)) -> (1000000000 = 1000000000)) ” &&
  “ (((-1) ≠ (-1)) -> (1000000000 = ((@Znth Int) ((-1)) (l_lowcost_2) ((0 : Int))))) ” &&
  “ (((-1) ≠ (-1)) -> (((0 : Int) <= (-1)) ∧ ((-1) < (0 : Int)))) ”
  &&  emp
)

theorem proof_of_prim_adjacency_matrix_entail_wit_16_2_running : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_goal.prim_adjacency_matrix_entail_wit_16_2_running := by
  change canonical_prim_adjacency_matrix_entail_wit_16_2_running
  unfold canonical_prim_adjacency_matrix_entail_wit_16_2_running
  right
  intro g src X n l_visited l_lowcost l_edge_parent s_after i minIndex min l_visited_2 l_lowcost_2 l_edge_parent_2 s i_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37
  intro heap hh
  have hmin:=min_vertex_in_range_empty g s 1000000000 l_lowcost_2 l_edge_parent_2
  have hsp:
    TT && emp
    |-- emp := by
    try simp only[H4,H11,H22,H23,H24,H33]
    exact fun _ h=>h.2
  have hp0 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H22,H23,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H22,H23,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : ((0 : Int) <= (state_vertex_count (s))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H22,H23,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : (INT_MIN <= 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H22,H23,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : (1000000000 <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H22,H23,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((s))) (Prim2_loop (g) (((state_vertex_count (s)) - 1))) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H22,H23,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : (growing_subgraph_state g (s)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H22,H23,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : (visited_matches_state g (s) l_visited_2) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H22,H23,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp8 : ((state_vertex_count ((s))) = (state_vertex_count (s))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H22,H23,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp9 : (selected_edges_match_state g (0 : Int) (s) (l_edge_parent_2)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H22,H23,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp10 : (lowcost_parent_match g (s) l_lowcost_2 (l_edge_parent_2) 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H22,H23,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp11 : (lowcost_sum_matches_state (s) l_lowcost_2) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H22,H23,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp12 : (((state_vertex_count (s)) < n) -> (candidate_vertex_exists_in_range n g (s) l_lowcost_2 (l_edge_parent_2) 1000000000)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H22,H23,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp13 : (min_vertex_in_range g (s) (0 : Int) 1000000000 (-1) l_lowcost_2 (l_edge_parent_2)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H22,H23,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp14 : (((-1) = (-1)) -> (1000000000 = 1000000000)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H22,H23,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp15 : (((-1) ≠ (-1)) -> (1000000000 = ((@Znth Int) ((-1)) (l_lowcost_2) ((0 : Int))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H22,H23,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp16 : (((-1) ≠ (-1)) -> (((0 : Int) <= (-1)) ∧ ((-1) < (0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H22,H23,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(l_edge_parent_2),(s), ?_⟩
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor

private noncomputable def canonical_prim_adjacency_matrix_entail_wit_17_1_running : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_edge_parent : (List E)) (s_after : St) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000)) (PreH11 : (PrimEnv g src)) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (growing_subgraph_state g s_after)) (PreH15 : (visited_matches_state g s_after l_visited)) (PreH16 : ((state_vertex_count (s_after)) = (i + 1))) (PreH17 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH18 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000)) (PreH19 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH20 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH21 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) ,
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
|--
  EX l_visited_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_edge_parent_2 : (List E), EX s : St,
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s) ” &&
  “ (visited_matches_state g s l_visited_2) ” &&
  “ ((state_vertex_count (s)) = (i + 1)) ” &&
  “ (selected_edges_match_state g src s l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000) ” &&
  “ (lowcost_sum_matches_state s l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ (((i + 1) < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) (((i + 1) - 1))) X) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (growing_subgraph_state g s_after) ” &&
  “ (visited_matches_state g s_after l_visited) ” &&
  “ ((state_vertex_count (s_after)) = (i + 1)) ” &&
  “ (selected_edges_match_state g src s_after l_edge_parent) ” &&
  “ (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000) ” &&
  “ (lowcost_sum_matches_state s_after l_lowcost) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited_2)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
) ∨
(
forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_edge_parent : (List E)) (s_after : St) (i : Int) (minIndex : Int) (min : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000)) (PreH11 : (PrimEnv g src)) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (growing_subgraph_state g s_after)) (PreH15 : (visited_matches_state g s_after l_visited)) (PreH16 : ((state_vertex_count (s_after)) = (i + 1))) (PreH17 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH18 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000)) (PreH19 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH20 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH21 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) ,
  TT && emp 
|--
  EX l_edge_parent_2 : (List E), EX s : St,
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (growing_subgraph_state g s) ” &&
  “ (visited_matches_state g s l_visited) ” &&
  “ ((state_vertex_count (s)) = (i + 1)) ” &&
  “ (selected_edges_match_state g (0 : Int) s l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s l_lowcost l_edge_parent_2 1000000000) ” &&
  “ (lowcost_sum_matches_state s l_lowcost) ” &&
  “ (((i + 1) < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent_2 1000000000)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) (((i + 1) - 1))) X) ”
  &&  emp
)

theorem proof_of_prim_adjacency_matrix_entail_wit_17_1_running : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_goal.prim_adjacency_matrix_entail_wit_17_1_running := by
  change canonical_prim_adjacency_matrix_entail_wit_17_1_running
  unfold canonical_prim_adjacency_matrix_entail_wit_17_1_running
  left
  intro matrix g src X n graph l_visited l_lowcost l_edge_parent s_after i minIndex min visited lowcost H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  have hm_heap:
    (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
    |-- “ adjacency_matrix_model n matrix g 1000000000 ” := by
    unfold GraphMatrixPtr.store_graph
    entailer!
  have hlen_heap:
    (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
    |-- “ Zlength l_lowcost=n ” := by
    prop_apply (naive_C_Rules.IntArray.full_Zlength lowcost n l_lowcost)
    entailer!
  intro heap hh
  have hm:=hm_heap heap hh
  have hlen:=hlen_heap heap hh
  have hcan:(i+1<n)→candidate_vertex_exists_in_range n g s_after l_lowcost l_edge_parent 1000000000:=by
    intro hi
    apply unfinished_connected_state_has_candidate_vertex_by_count n matrix g s_after l_lowcost l_edge_parent 1000000000 hm H11.prim_connected H14
    · exact ⟨src,H17.1⟩
    · rw[H16];exact hi
    · exact H18
  have hsp:
    (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
    |-- (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n (l_visited))
  ** (naive_C_Rules.IntArray.full lowcost n (l_lowcost)) := by
    try simp only[H7,H16]
    cancel
  have hp0 : (1 <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : ((i + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : (src = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : (2 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : (n < INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : (prim_input_weight_bound n 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : (PrimEnv g src) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : (growing_subgraph_state g (s_after)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp8 : (visited_matches_state g (s_after) (l_visited)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp9 : ((state_vertex_count ((s_after))) = (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp10 : (selected_edges_match_state g src (s_after) (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp11 : (lowcost_parent_match g (s_after) (l_lowcost) (l_edge_parent) 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp12 : (lowcost_sum_matches_state (s_after) (l_lowcost)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp13 : (lowcost_values_in_range 1000000000 (l_lowcost)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp14 : (((i + 1) < n) -> (candidate_vertex_exists_in_range n g (s_after) (l_lowcost) (l_edge_parent) 1000000000)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp15 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((s_after))) (Prim2_loop (g) (((i + 1) - 1))) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp16 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp17 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp18 : ((0 : Int) <= minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp19 : (minIndex < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp20 : (1 <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp21 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp22 : (src = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp23 : (2 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp24 : (n < INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp25 : (prim_input_weight_bound n 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp26 : (PrimEnv g src) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp27 : (INT_MIN <= min) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp28 : (min <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp29 : (growing_subgraph_state g s_after) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp30 : (visited_matches_state g s_after l_visited) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp31 : ((state_vertex_count (s_after)) = (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp32 : (selected_edges_match_state g src s_after l_edge_parent) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp33 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp34 : (lowcost_sum_matches_state s_after l_lowcost) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp35 : (lowcost_values_in_range 1000000000 l_lowcost) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  exact ⟨(l_visited),(l_lowcost),(l_edge_parent),(s_after),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hp27,hp28,hp29,hp30,hp31,hp32,hp33,hp34,hp35,hsp heap hh⟩

private noncomputable def canonical_prim_adjacency_matrix_entail_wit_17_2_running : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_edge_parent : (List E)) (s_after : St) (i : Int) (minIndex : Int) (min : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (i = (0 : Int))) (PreH6 : (minIndex = (0 : Int))) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000)) (PreH11 : (PrimEnv g src)) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (growing_subgraph_state g s_after)) (PreH15 : (visited_matches_state g s_after l_visited)) (PreH16 : ((state_vertex_count (s_after)) = (i + 1))) (PreH17 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH18 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000)) (PreH19 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH20 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH21 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) ,
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
|--
  EX l_visited_3 : (List Int), EX l_lowcost_3 : (List Int), EX l_edge_parent_3 : (List E), EX s_2 : St,
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited_3) ” &&
  “ ((state_vertex_count (s_2)) = (i + 1)) ” &&
  “ (selected_edges_match_state g src s_2 l_edge_parent_3) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost_3 l_edge_parent_3 1000000000) ” &&
  “ (lowcost_sum_matches_state s_2 l_lowcost_3) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_3) ” &&
  “ (((i + 1) < n) -> (candidate_vertex_exists_in_range n g s_2 l_lowcost_3 l_edge_parent_3 1000000000)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_2)) (Prim2_loop (g) (((i + 1) - 1))) X) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (i = (0 : Int)) ” &&
  “ (minIndex = (0 : Int)) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (INT_MIN <= min) ” &&
  “ (min <= INT_MAX) ” &&
  “ (growing_subgraph_state g s_after) ” &&
  “ (visited_matches_state g s_after l_visited) ” &&
  “ ((state_vertex_count (s_after)) = (i + 1)) ” &&
  “ (selected_edges_match_state g src s_after l_edge_parent) ” &&
  “ (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000) ” &&
  “ (lowcost_sum_matches_state s_after l_lowcost) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited_3)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_3)
) ∨
(
forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_edge_parent : (List E)) (s_after : St) (i : Int) (minIndex : Int) (min : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (i = (0 : Int))) (PreH6 : (minIndex = (0 : Int))) (PreH7 : (src = (0 : Int))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000)) (PreH11 : (PrimEnv g src)) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (growing_subgraph_state g s_after)) (PreH15 : (visited_matches_state g s_after l_visited)) (PreH16 : ((state_vertex_count (s_after)) = (i + 1))) (PreH17 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH18 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000)) (PreH19 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH20 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH21 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X)) ,
  TT && emp 
|--
  EX l_edge_parent_3 : (List E), EX s_2 : St,
  “ (1 <= ((0 : Int) + 1)) ” &&
  “ (((0 : Int) + 1) <= n) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited) ” &&
  “ ((state_vertex_count (s_2)) = ((0 : Int) + 1)) ” &&
  “ (selected_edges_match_state g (0 : Int) s_2 l_edge_parent_3) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost l_edge_parent_3 1000000000) ” &&
  “ (lowcost_sum_matches_state s_2 l_lowcost) ” &&
  “ ((((0 : Int) + 1) < n) -> (candidate_vertex_exists_in_range n g s_2 l_lowcost l_edge_parent_3 1000000000)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_2)) (Prim2_loop (g) ((((0 : Int) + 1) - 1))) X) ”
  &&  emp
)

theorem proof_of_prim_adjacency_matrix_entail_wit_17_2_running : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_goal.prim_adjacency_matrix_entail_wit_17_2_running := by
  change canonical_prim_adjacency_matrix_entail_wit_17_2_running
  unfold canonical_prim_adjacency_matrix_entail_wit_17_2_running
  left
  intro matrix g src X n graph l_visited l_lowcost l_edge_parent s_after i minIndex min visited lowcost H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  have hm_heap:
    (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
    |-- “ adjacency_matrix_model n matrix g 1000000000 ” := by
    unfold GraphMatrixPtr.store_graph
    entailer!
  have hlen_heap:
    (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
    |-- “ Zlength l_lowcost=n ” := by
    prop_apply (naive_C_Rules.IntArray.full_Zlength lowcost n l_lowcost)
    entailer!
  intro heap hh
  have hm:=hm_heap heap hh
  have hlen:=hlen_heap heap hh
  have hcan:(i+1<n)→candidate_vertex_exists_in_range n g s_after l_lowcost l_edge_parent 1000000000:=by
    intro hi
    apply unfinished_connected_state_has_candidate_vertex_by_count n matrix g s_after l_lowcost l_edge_parent 1000000000 hm H11.prim_connected H14
    · exact ⟨src,H17.1⟩
    · rw[H16];exact hi
    · exact H18
  have hsp:
    (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
    |-- (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n (l_visited))
  ** (naive_C_Rules.IntArray.full lowcost n (l_lowcost)) := by
    try simp only[H5,H6,H7,H16]
    cancel
  have hp0 : (1 <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H6,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : ((i + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H6,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : (src = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H6,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : (2 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H6,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : (n < INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H6,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : (prim_input_weight_bound n 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H6,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : (PrimEnv g src) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H6,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : (growing_subgraph_state g (s_after)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H6,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp8 : (visited_matches_state g (s_after) (l_visited)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H6,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp9 : ((state_vertex_count ((s_after))) = (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H6,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp10 : (selected_edges_match_state g src (s_after) (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H6,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp11 : (lowcost_parent_match g (s_after) (l_lowcost) (l_edge_parent) 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H6,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp12 : (lowcost_sum_matches_state (s_after) (l_lowcost)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H6,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp13 : (lowcost_values_in_range 1000000000 (l_lowcost)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H6,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp14 : (((i + 1) < n) -> (candidate_vertex_exists_in_range n g (s_after) (l_lowcost) (l_edge_parent) 1000000000)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H6,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp15 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((s_after))) (Prim2_loop (g) (((i + 1) - 1))) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H6,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp16 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H6,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp17 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H6,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp18 : ((0 : Int) <= minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H6,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp19 : (minIndex < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H6,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp20 : (i = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H6,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp21 : (minIndex = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H6,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp22 : (src = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H6,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp23 : (2 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H6,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp24 : (n < INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H6,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp25 : (prim_input_weight_bound n 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H6,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp26 : (PrimEnv g src) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H6,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp27 : (INT_MIN <= min) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H6,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp28 : (min <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H6,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp29 : (growing_subgraph_state g s_after) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H6,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp30 : (visited_matches_state g s_after l_visited) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H6,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp31 : ((state_vertex_count (s_after)) = (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H6,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp32 : (selected_edges_match_state g src s_after l_edge_parent) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H6,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp33 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H6,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp34 : (lowcost_sum_matches_state s_after l_lowcost) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H6,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp35 : (lowcost_values_in_range 1000000000 l_lowcost) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H5,H6,H7,H16] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  exact ⟨(l_visited),(l_lowcost),(l_edge_parent),(s_after),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hp27,hp28,hp29,hp30,hp31,hp32,hp33,hp34,hp35,hsp heap hh⟩

private noncomputable def canonical_prim_adjacency_matrix_entail_wit_18_1_running : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_edge_parent : (List E)) (s_after : St) (i : Int) (minIndex : Int) (min : Int) (l_visited_2 : (List Int)) (l_lowcost_2 : (List Int)) (l_edge_parent_2 : (List E)) (s : St) (i_2 : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : (i_2 >= n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000)) (PreH8 : (PrimEnv g src)) (PreH9 : (growing_subgraph_state g s)) (PreH10 : (visited_matches_state g s l_visited_2)) (PreH11 : ((state_vertex_count (s)) = i_2)) (PreH12 : (selected_edges_match_state g src s l_edge_parent_2)) (PreH13 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000)) (PreH14 : (lowcost_sum_matches_state s l_lowcost_2)) (PreH15 : (lowcost_values_in_range 1000000000 l_lowcost_2)) (PreH16 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000))) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1))) X)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < n)) (PreH20 : ((0 : Int) <= minIndex)) (PreH21 : (minIndex < n)) (PreH22 : (1 <= i)) (PreH23 : (i < n)) (PreH24 : (src = (0 : Int))) (PreH25 : (2 <= n)) (PreH26 : (n < INT_MAX)) (PreH27 : (prim_input_weight_bound n 1000000000)) (PreH28 : (PrimEnv g src)) (PreH29 : (INT_MIN <= min)) (PreH30 : (min <= INT_MAX)) (PreH31 : (growing_subgraph_state g s_after)) (PreH32 : (visited_matches_state g s_after l_visited)) (PreH33 : ((state_vertex_count (s_after)) = (i + 1))) (PreH34 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH35 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000)) (PreH36 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH37 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited_2)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
|--
  EX l_visited_3 : (List Int), EX l_lowcost_3 : (List Int), EX l_edge_parent_3 : (List E), EX s_2 : St,
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) = (lowcost_prefix_sum ((0 : Int)) (l_lowcost_3))) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited_3) ” &&
  “ ((state_vertex_count (s_2)) = n) ” &&
  “ (selected_edges_match_state g src s_2 l_edge_parent_3) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost_3 l_edge_parent_3 1000000000) ” &&
  “ (lowcost_sum_matches_state s_2 l_lowcost_3) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_3) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited_3)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_3)
) ∨
(
forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_edge_parent : (List E)) (s_after : St) (i : Int) (minIndex : Int) (min : Int) (l_visited_2 : (List Int)) (l_lowcost_2 : (List Int)) (l_edge_parent_2 : (List E)) (s : St) (i_2 : Int) ,
forall (PreH1 : (i_2 >= n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000)) (PreH8 : (PrimEnv g src)) (PreH9 : (growing_subgraph_state g s)) (PreH10 : (visited_matches_state g s l_visited_2)) (PreH11 : ((state_vertex_count (s)) = i_2)) (PreH12 : (selected_edges_match_state g src s l_edge_parent_2)) (PreH13 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000)) (PreH14 : (lowcost_sum_matches_state s l_lowcost_2)) (PreH15 : (lowcost_values_in_range 1000000000 l_lowcost_2)) (PreH16 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000))) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1))) X)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < n)) (PreH20 : ((0 : Int) <= minIndex)) (PreH21 : (minIndex < n)) (PreH22 : (1 <= i)) (PreH23 : (i < n)) (PreH24 : (src = (0 : Int))) (PreH25 : (2 <= n)) (PreH26 : (n < INT_MAX)) (PreH27 : (prim_input_weight_bound n 1000000000)) (PreH28 : (PrimEnv g src)) (PreH29 : (INT_MIN <= min)) (PreH30 : (min <= INT_MAX)) (PreH31 : (growing_subgraph_state g s_after)) (PreH32 : (visited_matches_state g s_after l_visited)) (PreH33 : ((state_vertex_count (s_after)) = (i + 1))) (PreH34 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH35 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000)) (PreH36 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH37 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  TT && emp 
|--
  EX l_edge_parent_3 : (List E), EX s_2 : St,
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) = (lowcost_prefix_sum ((0 : Int)) (l_lowcost_2))) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited_2) ” &&
  “ ((state_vertex_count (s_2)) = n) ” &&
  “ (selected_edges_match_state g (0 : Int) s_2 l_edge_parent_3) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost_2 l_edge_parent_3 1000000000) ” &&
  “ (lowcost_sum_matches_state s_2 l_lowcost_2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  emp
)

theorem proof_of_prim_adjacency_matrix_entail_wit_18_1_running : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_goal.prim_adjacency_matrix_entail_wit_18_1_running := by
  change canonical_prim_adjacency_matrix_entail_wit_18_1_running
  unfold canonical_prim_adjacency_matrix_entail_wit_18_1_running
  left
  intro matrix g src X n graph l_visited l_lowcost l_edge_parent s_after i minIndex min l_visited_2 l_lowcost_2 l_edge_parent_2 s i_2 visited lowcost H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37
  have hm_heap:
    (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited_2)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
    |-- “ adjacency_matrix_model n matrix g 1000000000 ” := by
    unfold GraphMatrixPtr.store_graph
    entailer!
  have hlen_heap:
    (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited_2)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
    |-- “ Zlength l_lowcost_2=n ” := by
    prop_apply (naive_C_Rules.IntArray.full_Zlength lowcost n l_lowcost_2)
    entailer!
  intro heap hh
  have hm:=hm_heap heap hh
  have hlen:=hlen_heap heap hh
  have hfinish:=Prim2_loop_finish n matrix g 1000000000 i_2 X s H8.1 hm (by omega) (by omega) H17
  have hzero:lowcost_prefix_sum 0 l_lowcost_2=0:=by rfl
  have hsp:
    (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited_2)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
    |-- (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n (l_visited_2))
  ** (naive_C_Rules.IntArray.full lowcost n (l_lowcost_2)) := by
    try simp only[H4,H11,H24,H33]
    cancel
  have hp0 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : ((0 : Int) = (lowcost_prefix_sum ((0 : Int)) ((l_lowcost_2)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : (src = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : (2 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : (n < INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : (prim_input_weight_bound n 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : (PrimEnv g src) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp8 : (growing_subgraph_state g (s)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp9 : (visited_matches_state g (s) (l_visited_2)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp10 : ((state_vertex_count ((s))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp11 : (selected_edges_match_state g src (s) (l_edge_parent_2)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp12 : (lowcost_parent_match g (s) (l_lowcost_2) (l_edge_parent_2) 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp13 : (lowcost_sum_matches_state (s) (l_lowcost_2)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp14 : (lowcost_values_in_range 1000000000 (l_lowcost_2)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp15 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((s))) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  exact ⟨(l_visited_2),(l_lowcost_2),(l_edge_parent_2),(s),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hsp heap hh⟩

private noncomputable def canonical_prim_adjacency_matrix_entail_wit_18_2_running : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_edge_parent : (List E)) (s_after : St) (i : Int) (minIndex : Int) (min : Int) (l_visited_2 : (List Int)) (l_lowcost_2 : (List Int)) (l_edge_parent_2 : (List E)) (s : St) (i_2 : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : (i_2 >= n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000)) (PreH8 : (PrimEnv g src)) (PreH9 : (growing_subgraph_state g s)) (PreH10 : (visited_matches_state g s l_visited_2)) (PreH11 : ((state_vertex_count (s)) = i_2)) (PreH12 : (selected_edges_match_state g src s l_edge_parent_2)) (PreH13 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000)) (PreH14 : (lowcost_sum_matches_state s l_lowcost_2)) (PreH15 : (lowcost_values_in_range 1000000000 l_lowcost_2)) (PreH16 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000))) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1))) X)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < n)) (PreH20 : ((0 : Int) <= minIndex)) (PreH21 : (minIndex < n)) (PreH22 : (i = (0 : Int))) (PreH23 : (minIndex = (0 : Int))) (PreH24 : (src = (0 : Int))) (PreH25 : (2 <= n)) (PreH26 : (n < INT_MAX)) (PreH27 : (prim_input_weight_bound n 1000000000)) (PreH28 : (PrimEnv g src)) (PreH29 : (INT_MIN <= min)) (PreH30 : (min <= INT_MAX)) (PreH31 : (growing_subgraph_state g s_after)) (PreH32 : (visited_matches_state g s_after l_visited)) (PreH33 : ((state_vertex_count (s_after)) = (i + 1))) (PreH34 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH35 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000)) (PreH36 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH37 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited_2)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
|--
  EX l_visited_3 : (List Int), EX l_lowcost_3 : (List Int), EX l_edge_parent_3 : (List E), EX s_2 : St,
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) = (lowcost_prefix_sum ((0 : Int)) (l_lowcost_3))) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited_3) ” &&
  “ ((state_vertex_count (s_2)) = n) ” &&
  “ (selected_edges_match_state g src s_2 l_edge_parent_3) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost_3 l_edge_parent_3 1000000000) ” &&
  “ (lowcost_sum_matches_state s_2 l_lowcost_3) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_3) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited_3)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_3)
) ∨
(
forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_edge_parent : (List E)) (s_after : St) (i : Int) (minIndex : Int) (min : Int) (l_visited_2 : (List Int)) (l_lowcost_2 : (List Int)) (l_edge_parent_2 : (List E)) (s : St) (i_2 : Int) ,
forall (PreH1 : (i_2 >= n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000)) (PreH8 : (PrimEnv g src)) (PreH9 : (growing_subgraph_state g s)) (PreH10 : (visited_matches_state g s l_visited_2)) (PreH11 : ((state_vertex_count (s)) = i_2)) (PreH12 : (selected_edges_match_state g src s l_edge_parent_2)) (PreH13 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000)) (PreH14 : (lowcost_sum_matches_state s l_lowcost_2)) (PreH15 : (lowcost_values_in_range 1000000000 l_lowcost_2)) (PreH16 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000))) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1))) X)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < n)) (PreH20 : ((0 : Int) <= minIndex)) (PreH21 : (minIndex < n)) (PreH22 : (i = (0 : Int))) (PreH23 : (minIndex = (0 : Int))) (PreH24 : (src = (0 : Int))) (PreH25 : (2 <= n)) (PreH26 : (n < INT_MAX)) (PreH27 : (prim_input_weight_bound n 1000000000)) (PreH28 : (PrimEnv g src)) (PreH29 : (INT_MIN <= min)) (PreH30 : (min <= INT_MAX)) (PreH31 : (growing_subgraph_state g s_after)) (PreH32 : (visited_matches_state g s_after l_visited)) (PreH33 : ((state_vertex_count (s_after)) = (i + 1))) (PreH34 : (selected_edges_match_state g src s_after l_edge_parent)) (PreH35 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000)) (PreH36 : (lowcost_sum_matches_state s_after l_lowcost)) (PreH37 : (lowcost_values_in_range 1000000000 l_lowcost)) ,
  TT && emp 
|--
  EX l_edge_parent_3 : (List E), EX s_2 : St,
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) = (lowcost_prefix_sum ((0 : Int)) (l_lowcost_2))) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited_2) ” &&
  “ ((state_vertex_count (s_2)) = n) ” &&
  “ (selected_edges_match_state g (0 : Int) s_2 l_edge_parent_3) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost_2 l_edge_parent_3 1000000000) ” &&
  “ (lowcost_sum_matches_state s_2 l_lowcost_2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  emp
)

theorem proof_of_prim_adjacency_matrix_entail_wit_18_2_running : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_goal.prim_adjacency_matrix_entail_wit_18_2_running := by
  change canonical_prim_adjacency_matrix_entail_wit_18_2_running
  unfold canonical_prim_adjacency_matrix_entail_wit_18_2_running
  left
  intro matrix g src X n graph l_visited l_lowcost l_edge_parent s_after i minIndex min l_visited_2 l_lowcost_2 l_edge_parent_2 s i_2 visited lowcost H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37
  have hm_heap:
    (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited_2)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
    |-- “ adjacency_matrix_model n matrix g 1000000000 ” := by
    unfold GraphMatrixPtr.store_graph
    entailer!
  have hlen_heap:
    (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited_2)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
    |-- “ Zlength l_lowcost_2=n ” := by
    prop_apply (naive_C_Rules.IntArray.full_Zlength lowcost n l_lowcost_2)
    entailer!
  intro heap hh
  have hm:=hm_heap heap hh
  have hlen:=hlen_heap heap hh
  have hfinish:=Prim2_loop_finish n matrix g 1000000000 i_2 X s H8.1 hm (by omega) (by omega) H17
  have hzero:lowcost_prefix_sum 0 l_lowcost_2=0:=by rfl
  have hsp:
    (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited_2)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
    |-- (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n (l_visited_2))
  ** (naive_C_Rules.IntArray.full lowcost n (l_lowcost_2)) := by
    try simp only[H4,H11,H22,H23,H24,H33]
    cancel
  have hp0 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H22,H23,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H22,H23,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : ((0 : Int) = (lowcost_prefix_sum ((0 : Int)) ((l_lowcost_2)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H22,H23,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : (src = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H22,H23,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : (2 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H22,H23,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : (n < INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H22,H23,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : (prim_input_weight_bound n 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H22,H23,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : (PrimEnv g src) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H22,H23,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp8 : (growing_subgraph_state g (s)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H22,H23,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp9 : (visited_matches_state g (s) (l_visited_2)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H22,H23,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp10 : ((state_vertex_count ((s))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H22,H23,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp11 : (selected_edges_match_state g src (s) (l_edge_parent_2)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H22,H23,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp12 : (lowcost_parent_match g (s) (l_lowcost_2) (l_edge_parent_2) 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H22,H23,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp13 : (lowcost_sum_matches_state (s) (l_lowcost_2)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H22,H23,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp14 : (lowcost_values_in_range 1000000000 (l_lowcost_2)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H22,H23,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp15 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((s))) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H11,H22,H23,H24,H33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  exact ⟨(l_visited_2),(l_lowcost_2),(l_edge_parent_2),(s),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hsp heap hh⟩

private noncomputable def canonical_prim_adjacency_matrix_entail_wit_19_running : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_edge_parent : (List E)) (s : St) (i : Int) (ret : Int) (visited : Int) (lowcost : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (lowcost_prefix_sum (i) (l_lowcost)))) (PreH5 : (src = (0 : Int))) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : (growing_subgraph_state g s)) (PreH11 : (visited_matches_state g s l_visited)) (PreH12 : ((state_vertex_count (s)) = n)) (PreH13 : (selected_edges_match_state g src s l_edge_parent)) (PreH14 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH15 : (lowcost_sum_matches_state s l_lowcost)) (PreH16 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (naive_C_Rules.IntArray.full lowcost n l_lowcost)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited)
|--
  EX l_visited_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_2 : St,
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((ret + (Znth i l_lowcost (0 : Int))) = (lowcost_prefix_sum ((i + 1)) (l_lowcost_2))) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited_2) ” &&
  “ ((state_vertex_count (s_2)) = n) ” &&
  “ (selected_edges_match_state g src s_2 l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost_2 l_edge_parent_2 1000000000) ” &&
  “ (lowcost_sum_matches_state s_2 l_lowcost_2) ” &&
  “ (lowcost_values_in_range 1000000000 l_lowcost_2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited_2)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
) ∨
(
forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (l_visited : (List Int)) (l_lowcost : (List Int)) (l_edge_parent : (List E)) (s : St) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (lowcost_prefix_sum (i) (l_lowcost)))) (PreH5 : (src = (0 : Int))) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : (growing_subgraph_state g s)) (PreH11 : (visited_matches_state g s l_visited)) (PreH12 : ((state_vertex_count (s)) = n)) (PreH13 : (selected_edges_match_state g src s l_edge_parent)) (PreH14 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000)) (PreH15 : (lowcost_sum_matches_state s l_lowcost)) (PreH16 : (lowcost_values_in_range 1000000000 l_lowcost)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  TT && emp 
|--
  EX l_edge_parent_2 : (List E), EX s_2 : St,
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (state_vertex_count (s))) ” &&
  “ (((lowcost_prefix_sum (i) (l_lowcost)) + (Znth i l_lowcost (0 : Int))) = (lowcost_prefix_sum ((i + 1)) (l_lowcost))) ” &&
  “ (selected_edges_match_state g (0 : Int) s l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s l_lowcost l_edge_parent_2 1000000000) ”
  &&  emp
)

theorem proof_of_prim_adjacency_matrix_entail_wit_19_running : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_goal.prim_adjacency_matrix_entail_wit_19_running := by
  change canonical_prim_adjacency_matrix_entail_wit_19_running
  unfold canonical_prim_adjacency_matrix_entail_wit_19_running
  right
  intro g src X n l_visited l_lowcost l_edge_parent s i ret H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  intro heap hh
  have hsum:=(lowcost_prefix_sum_snoc i l_lowcost (by omega)).symm
  have hsp:
    TT && emp
    |-- emp := by
    try simp only[H4,H5,H12]
    exact fun _ h=>h.2
  have hp0 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H5,H12] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : ((i + 1) <= (state_vertex_count (s))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H5,H12] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : (((lowcost_prefix_sum (i) (l_lowcost)) + (Znth i l_lowcost (0 : Int))) = (lowcost_prefix_sum ((i + 1)) (l_lowcost))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H5,H12] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : (growing_subgraph_state g (s)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H5,H12] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : (visited_matches_state g (s) l_visited) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H5,H12] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : ((state_vertex_count ((s))) = (state_vertex_count (s))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H5,H12] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : (selected_edges_match_state g (0 : Int) (s) (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H5,H12] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : (lowcost_parent_match g (s) l_lowcost (l_edge_parent) 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H5,H12] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp8 : (lowcost_sum_matches_state (s) l_lowcost) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H5,H12] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp9 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((s))) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H5,H12] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(l_edge_parent),(s), ?_⟩
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor

private noncomputable def canonical_prim_adjacency_matrix_return_wit_1_running : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix : (List (List Int))) (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (graph : Int) (l : (List Int)) (l_2 : (List Int)) (l_edge_parent : (List E)) (s : St) (i : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (lowcost_prefix_sum (i) (l_2)))) (PreH5 : (src = (0 : Int))) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : (growing_subgraph_state g s)) (PreH11 : (visited_matches_state g s l)) (PreH12 : ((state_vertex_count (s)) = n)) (PreH13 : (selected_edges_match_state g src s l_edge_parent)) (PreH14 : (lowcost_parent_match g s l_2 l_edge_parent 1000000000)) (PreH15 : (lowcost_sum_matches_state s l_2)) (PreH16 : (lowcost_values_in_range 1000000000 l_2)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
|--
  EX rg : G,
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ” &&
  “ (prim_result_weight rg ret) ” &&
  “ (prim_result_weight_in_int64_range rg) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
) ∨
(
forall (g : G) (src : Int) (X : (Unit -> (St -> Prop))) (n : Int) (l : (List Int)) (l_2 : (List Int)) (l_edge_parent : (List E)) (s : St) (i : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (lowcost_prefix_sum (i) (l_2)))) (PreH5 : (src = (0 : Int))) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000)) (PreH9 : (PrimEnv g src)) (PreH10 : (growing_subgraph_state g s)) (PreH11 : (visited_matches_state g s l)) (PreH12 : ((state_vertex_count (s)) = n)) (PreH13 : (selected_edges_match_state g src s l_edge_parent)) (PreH14 : (lowcost_parent_match g s l_2 l_edge_parent 1000000000)) (PreH15 : (lowcost_sum_matches_state s l_2)) (PreH16 : (lowcost_values_in_range 1000000000 l_2)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X)) ,
  TT && emp 
|--
  EX rg : G,
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ” &&
  “ (prim_result_weight rg (lowcost_prefix_sum (i) (l_2))) ” &&
  “ (prim_result_weight_in_int64_range rg) ”
  &&  emp
)

theorem proof_of_prim_adjacency_matrix_return_wit_1_running : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_goal.prim_adjacency_matrix_return_wit_1_running := by
  change canonical_prim_adjacency_matrix_return_wit_1_running
  unfold canonical_prim_adjacency_matrix_return_wit_1_running
  left
  intro matrix g src X n graph l l_2 l_edge_parent s i ret H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  have hm_heap:
    (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
    |-- “ adjacency_matrix_model n matrix g 1000000000 ” := by
    unfold GraphMatrixPtr.store_graph
    entailer!
  intro heap hh
  have hm:=hm_heap heap hh
  have hi:i=n:=by omega
  have htotal:=lowcost_prefix_sum_full_state n matrix g 1000000000 s l_2 hm H10 H12 H15
  have hresult:prim_result_weight s.graph_in_state (lowcost_prefix_sum i l_2):=by
    change lowcost_prefix_sum i l_2=graph_total_weight s.graph_in_state
    rw[hi];exact htotal
  have hbound:=lowcost_prefix_sum_bound l_2 1000000000 n (by omega) (by omega) (fun v hv=>H16 v (by
    have hb:=(SumLib.In_Zrange 0 n v).mpr hv
    have hv':v∈g.graph_vertices:=(hm.2.1 v).mpr hv
    have hl:=H14.1 v hv'
    exact hl.1))
  have hrange:prim_result_weight_in_int64_range s.graph_in_state:=by
    change INT64_MIN≤graph_total_weight s.graph_in_state ∧ graph_total_weight s.graph_in_state≤INT64_MAX
    rw[←htotal]
    have hw:=H8.2
    constructor
    · change (-9223372036854775808:Int)≤_;omega
    · exact hbound.2.trans hw
  have hsafe:safeExec (prim_state_graph_matches s.graph_in_state) (MonadLib.StateRelMonad.ret ()) X:=by
    obtain ⟨st,hst,hs⟩:=H17
    change st=s at hst
    subst st
    exact ⟨s,rfl,hs⟩
  have hsp:
    (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
    |-- (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix) := by
    try simp only[H4,H5,H12]
    cancel
  have hp0 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches ((s.graph_in_state))) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H5,H12] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : (prim_result_weight (s.graph_in_state) ret) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H5,H12] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : (prim_result_weight_in_int64_range (s.graph_in_state)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,H4,H5,H12] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  exact ⟨(s.graph_in_state),hp0,hp1,hp2,hsp heap hh⟩

private noncomputable def canonical_prim_adjacency_matrix_low_level_spec_entail_high_level_spec : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
forall (matrix : (List (List Int))) (g : G) (src : Int) (n : Int) (graph : Int) ,
  (“ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix))
|--
  EX matrix_2 : (List (List Int)),
  EX g_2 : G,
  EX src_2 : Int,
  EX X : (Unit -> (St -> Prop)),
  (“ (src_2 = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g_2 src_2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g_2) (src_2)) (Prim2 (g_2)) X) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g_2) (1000000000)) graph matrix_2))
  **
  (ALL retval : Int,
  (EX rg_2 : G,
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ” &&
  “ (prim_result_weight rg_2 retval) ” &&
  “ (prim_result_weight_in_int64_range rg_2) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g_2) (1000000000)) graph matrix_2))
  -*
  (EX rg : G,
  “ (return_is_mst g rg) ” &&
  “ (prim_result_weight rg retval) ” &&
  “ (prim_result_weight_in_int64_range rg) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)))

theorem proof_of_prim_adjacency_matrix_low_level_spec_entail_high_level_spec : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_goal.prim_adjacency_matrix_low_level_spec_entail_high_level_spec := by
  change canonical_prim_adjacency_matrix_low_level_spec_entail_high_level_spec
  unfold canonical_prim_adjacency_matrix_low_level_spec_entail_high_level_spec
  intro matrix g src n graph
  unfold GraphMatrixPtr.store_graph
  pureIntros
  have henv:PrimEnv g src:=by assumption
  let X:Unit→St→Prop:=fun _ st=>return_is_mst g st.graph_in_state
  have hsafe:safeExec (initStPred g src) (Prim2 g) X:=by
    refine ⟨initSt g src,rfl,?_⟩
    intro r st hr
    exact Prim2_correct_concrete g src henv _ r st rfl hr
  Exists matrix g src X
  entailer!
  apply Automation.allp_right_rule
  intro retval
  apply Automation.apply_sepcon_adjoint_rule
  Intros rg
  pureIntros
  have hr:safeExec (prim_state_graph_matches rg) (MonadLib.StateRelMonad.ret ()) X:=by assumption
  obtain ⟨st,hst,ht⟩:=hr
  have hresult:return_is_mst g rg:=by
    have hh:=ht () st ⟨rfl,rfl⟩
    change return_is_mst g st.graph_in_state at hh
    change st.graph_in_state=rg at hst
    exact hst ▸ hh
  Exists rg
  entailer!

end SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_proof_manual
