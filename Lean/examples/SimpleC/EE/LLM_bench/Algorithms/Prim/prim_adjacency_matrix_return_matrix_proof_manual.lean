import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal
import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_proof_auto

set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_proof_manual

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


open SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_lib
open GraphLib MonadLib.StateRelMonad
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

private theorem merge_int (p i n value:Int) (xs:List Int) (hi:0≤i ∧ i<n):
    ((p+i*sizeof(INT)) # Int |-> value) ** naive_C_Rules.IntArray.missing_i p i 0 n xs |--
      naive_C_Rules.IntArray.full p n (replace_Znth i value xs):=
  naive_C_Rules.IntArray.missing_i_merge_to_full p i n value xs hi



private theorem graph_model (n : Int) (g : G) (p : Int) (m : List (List Int)) :
    GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model n g 1000000000) p m |--
      “ adjacency_matrix_model n m g 1000000000 ” := by
  unfold GraphMatrixPtr.store_graph
  entailer!

private theorem empty_matrix (p:Int) : emp |-- naive_C_Rules.IntPtrArray2.full p 0 [] := by
  unfold SimpleC.SL.PtrArray2Lib.PtrArray2LibSig.PtrArray2Facade.full
    SimpleC.SL.PtrArray2LibCore.PtrArray2LibCoreSig.PtrArray2Lib.full
  Exists ([] : List Int)
  change emp |-- “ Zlength ([] : List Int)=0 ∧ Zlength ([] : List (List Int))=0 ” && (naive_C_Rules.PtrArray.full p 0 [] ** emp)
  sep_apply_right (naive_C_Rules.PtrArray.full_empty p 0).2
  entailer!


private theorem append_matrix_row (p i rp:Int) (rows:List (List Int)) (row:List Int) (hi:0≤i) :
    letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
    naive_C_Rules.IntPtrArray2.full p i rows ** ((p+i*sizeof(PTR)) # Ptr |-> rp) **
      naive_C_Rules.IntArray.full rp (Zlength row) row |--
    naive_C_Rules.IntPtrArray2.full p (i+1) (rows++[row]) := by
  unfold SimpleC.SL.PtrArray2Lib.PtrArray2LibSig.PtrArray2Facade.full
    SimpleC.SL.PtrArray2LibCore.PtrArray2LibCoreSig.PtrArray2Lib.full
  Intros ptrs
  pureIntros
  have hp : Zlength ptrs=i ∧ Zlength rows=i := by assumption
  have hrows : naive_C_Rules.IntPtrArray2.row_blocks ptrs rows ** naive_C_Rules.IntArray.full rp (Zlength row) row |--
      naive_C_Rules.IntPtrArray2.row_blocks (ptrs++[rp]) (rows++[row]) := by
    unfold SimpleC.SL.PtrArray2Lib.PtrArray2LibSig.PtrArray2Facade.row_blocks
      SimpleC.SL.PtrArray2LibCore.PtrArray2LibCoreSig.PtrArray2Lib.row_blocks
    rw [combine_app ptrs [rp] rows [row] (by change (ptrs.length : Int)=i ∧ (rows.length : Int)=i at hp; omega), List.map_append]
    simp only [Unifysl.LogicGenerator.demo932.DerivedNamesSig.iter_sepcon,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact fun _ h=>h
  sep_apply hrows
  sep_apply (naive_C_Rules.PtrArray.full_to_seg p i ptrs)
  sep_apply (naive_C_Rules.PtrArray.seg_single p i rp)
  sep_apply (naive_C_Rules.PtrArray.seg_merge_to_full p 0 i (i+1) ptrs [rp] (by omega))
  simp only [Int.zero_mul,Int.add_zero,Int.sub_zero]
  Exists (ptrs++[rp])
  entailer!
  all_goals simp only [Zlength_app,Zlength_cons,Zlength_nil] <;> omega


private theorem graph_intro (n:Int) (g:G) (p:Int) (m:List (List Int))
    (hm:adjacency_matrix_model n m g 1000000000) :
    naive_C_Rules.IntPtrArray2.full p n m |-- GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model n g 1000000000) p m := by
  unfold GraphMatrixPtr.store_graph
  entailer!


theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_1 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_1
  right
  intro g src X n PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7
  intro heap hh
  have hsp:
    TT && emp
    |-- emp := by
    try simp only[PreH1]
    exact fun _ h=>h.2
  have hp0 : (((@repeat_Z Int) ((0 : Int)) ((0 : Int))) = (@List.nil Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH1] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor


theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_2 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_2
  right
  intro g src X n i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10
  intro heap hh
  have hrepeat:repeat_Z (0:Int) i++[0]=repeat_Z _ (i+1):=(naive_C_Rules.repeat_Z_tail _ i (by omega)).symm
  have hsp:
    TT && emp
    |-- emp := by
    try simp only[PreH4]
    exact fun _ h=>h.2
  have hp0 : ((((@repeat_Z Int) ((0 : Int)) (i)) ++ ((0 : Int) :: (@List.nil Int))) = ((@repeat_Z Int) ((0 : Int)) ((i + 1)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH4] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor


theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_3 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_3 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_3
  right
  intro g src X n i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10
  intro heap hh
  have hi:i=n:=by omega
  have hsp:
    TT && emp
    |-- emp := by
    try simp only[PreH4,hi]
    exact fun _ h=>h.2
  have hp0 : (((@repeat_Z Int) ((0 : Int)) (i)) = ((@repeat_Z Int) ((0 : Int)) (n))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH4,hi] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : (((@repeat_Z Int) (1000000000) ((0 : Int))) = (@List.nil Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH4,hi] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor


theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_4 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_4 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_4
  right
  intro g src X n i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10
  intro heap hh
  have hrepeat:repeat_Z (1000000000:Int) i++[1000000000]=repeat_Z _ (i+1):=(naive_C_Rules.repeat_Z_tail _ i (by omega)).symm
  have hsp:
    TT && emp
    |-- emp := by
    try simp only[PreH4]
    exact fun _ h=>h.2
  have hp0 : ((((@repeat_Z Int) (1000000000) (i)) ++ (1000000000 :: (@List.nil Int))) = ((@repeat_Z Int) (1000000000) ((i + 1)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH4] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor


theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_5 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_5 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_5
  right
  intro g src X n i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10
  intro heap hh
  have hi:i=n:=by omega
  have hsp:
    TT && emp
    |-- emp := by
    try simp only[PreH4,hi]
    exact fun _ h=>h.2
  have hp0 : (((@repeat_Z Int) (1000000000) (i)) = ((@repeat_Z Int) (1000000000) (n))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH4,hi] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor


theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_6 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_6 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_6
  right
  intro g src X n i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10
  have hr := (naive_C_Rules.repeat_Z_tail (-1:Int) i (by omega)).symm
  entailer!

theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_7_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_7_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_7_boot
  right
  intro g src X n i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10
  have hi : i=n := by omega
  rw [hi]
  entailer!

theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_9_1_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_9_1_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_9_1_boot
  right
  intro g src X n l_visited l_lowcost l_vertex_parent l_edge_parent s j i min minIndex PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25
  intro heap hh
  have hinitlen:Zlength (repeat_Z (1000000000:Int) n)=n:=by simp only[repeat_Z,Zlength,List.length_replicate,Int.ofNat_eq_coe];omega
  have hllen:Zlength l_lowcost=n:=by rw[PreH21,Zlength_replace_Znth,hinitlen]
  have hb:=PreH22 j (by rw[hllen];omega)
  have hzero:Znth 0 l_lowcost 0=0:=by rw[PreH21,Znth_replace_Znth_Same 0 _ 0 0 (by rw[hinitlen];omega)]
  have hj:j=0:=by by_contra hn;have hx:=PreH19 (by omega);omega
  have hz:Znth j l_lowcost 0=0:=by rw[hj,hzero]
  have hz2:Znth j (replace_Znth 0 (0:Int) (repeat_Z 1000000000 n)) 0=0:=by simpa only[PreH21] using hz
  have hsp:
    TT && emp
    |-- emp := by
    try simp only[PreH8,PreH16,PreH21,PreH23,PreH25,hj]
    exact fun _ h=>h.2
  have hp0 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH16,PreH21,PreH23,PreH25,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : ((j + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH16,PreH21,PreH23,PreH25,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : (INT_MIN <= (Znth j ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH16,PreH21,PreH23,PreH25,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : ((Znth j ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) (0 : Int)) <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH16,PreH21,PreH23,PreH25,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : (((j + 1) = (0 : Int)) -> (((Znth j ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) (0 : Int)) = 1000000000) ∧ (j = (-1)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH16,PreH21,PreH23,PreH25,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : ((1 <= (j + 1)) -> (((Znth j ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) (0 : Int)) = (0 : Int)) ∧ (j = (0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH16,PreH21,PreH23,PreH25,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : ((j ≠ (-1)) -> (((0 : Int) <= j) ∧ (j < (j + 1)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH16,PreH21,PreH23,PreH25,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : (lowcost_values_in_range 1000000000 ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH16,PreH21,PreH23,PreH25,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(s), ?_⟩
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor


theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_9_3_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_9_3_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_9_3_boot
  right
  intro g src X n l_visited l_lowcost l_vertex_parent l_edge_parent s j i min minIndex PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30
  intro heap hh
  have hno:¬candidate_vertex g s l_lowcost l_edge_parent 1000000000 j:=by
    rintro ⟨hv,hout,_⟩
    exact hout ((PreH19 j hv).mp PreH1)
  have hn:=min_vertex_in_range_skip_not_candidate g s j 1000000000 minIndex l_lowcost l_edge_parent (by omega) hno PreH27
  have hsp:
    TT && emp
    |-- emp := by
    try simp only[PreH7,PreH20]
    exact fun _ h=>h.2
  have hp0 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH7,PreH20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : ((j + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH7,PreH20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((s))) (Prim2_loop (g) (((state_vertex_count (s)) - 1))) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH7,PreH20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : (growing_subgraph_state g (s)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH7,PreH20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : (visited_matches_state g (s) l_visited) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH7,PreH20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : ((state_vertex_count ((s))) = (state_vertex_count (s))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH7,PreH20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : (selected_edges_match_state g (0 : Int) (s) (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH7,PreH20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : (lowcost_parent_match g (s) l_lowcost (l_edge_parent) 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH7,PreH20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp8 : (lowcost_sum_matches_state (s) l_lowcost) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH7,PreH20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp9 : (((state_vertex_count (s)) < n) -> (candidate_vertex_exists_in_range n g (s) l_lowcost (l_edge_parent) 1000000000)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH7,PreH20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp10 : (min_vertex_in_range g (s) (j + 1) 1000000000 minIndex l_lowcost (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH7,PreH20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp11 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < (j + 1)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH7,PreH20] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(l_edge_parent),(s), ?_⟩
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor
  all_goals (try simpa only [PreH7] using PreH22)
  all_goals first
    | (simpa only [PreH7] using PreH22)

theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_9_6_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_9_6_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_9_6_boot
  right
  intro g src X n l_visited l_lowcost l_vertex_parent l_edge_parent s j i min minIndex PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31
  intro heap hh
  have hn:=min_vertex_in_range_skip_not_better_from_value g s j 1000000000 min minIndex l_lowcost l_edge_parent (by omega) PreH28 PreH1 PreH29 PreH30
  have hsp:
    TT && emp
    |-- emp := by
    try simp only[PreH8,PreH21]
    exact fun _ h=>h.2
  have hp0 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH21] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : ((j + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH21] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((s))) (Prim2_loop (g) (((state_vertex_count (s)) - 1))) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH21] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : (growing_subgraph_state g (s)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH21] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : (visited_matches_state g (s) l_visited) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH21] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : ((state_vertex_count ((s))) = (state_vertex_count (s))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH21] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : (selected_edges_match_state g (0 : Int) (s) (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH21] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : (lowcost_parent_match g (s) l_lowcost (l_edge_parent) 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH21] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp8 : (lowcost_sum_matches_state (s) l_lowcost) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH21] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp9 : (((state_vertex_count (s)) < n) -> (candidate_vertex_exists_in_range n g (s) l_lowcost (l_edge_parent) 1000000000)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH21] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp10 : (min_vertex_in_range g (s) (j + 1) 1000000000 minIndex l_lowcost (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH21] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp11 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < (j + 1)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH21] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(l_edge_parent),(s), ?_⟩
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor
  all_goals (try simpa only [PreH8] using PreH23)
  all_goals first
    | (simpa only [PreH8] using PreH23)

theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_10_1_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_10_1_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_10_1_boot
  right
  intro g src X n l_visited l_lowcost l_vertex_parent l_edge_parent s j i min minIndex PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23
  intro heap hh
  have hj:j=n:=by omega
  have hmin:=PreH17 (by omega)
  have hsp:
    TT && emp
    |-- emp := by
    try simp only[PreH6,PreH14,PreH19,PreH21,PreH23,hj]
    exact fun _ h=>h.2
  have hp0 : (j = n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH6,PreH14,PreH19,PreH21,PreH23,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : ((0 : Int) <= minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH6,PreH14,PreH19,PreH21,PreH23,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : (minIndex < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH6,PreH14,PreH19,PreH21,PreH23,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : (min = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH6,PreH14,PreH19,PreH21,PreH23,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : (minIndex = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH6,PreH14,PreH19,PreH21,PreH23,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : (lowcost_values_in_range 1000000000 ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH6,PreH14,PreH19,PreH21,PreH23,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(s), ?_⟩
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor


theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_11_1_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_11_1_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_11_1_boot
  right
  intro matrix g src X n graph l_visited l_lowcost l_vertex_parent l_edge_parent s i minIndex min row_ptr __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24
  intro heap hh
  have hm:adjacency_matrix_model n matrix g 1000000000:=PreH1
  have hrow:=hm.1.2 minIndex (by omega)
  have hcount:=initSt_state_vertex_count g src
  have hgrow:=initSt_growing_subgraph_state g src PreH13
  have hsafe:=initStPred_Prim2_to_loop0 g src X PreH17
  have hsum:=initSt_lowcost_sum_matches_state n g src 1000000000 PreH8 (by omega) PreH12
  have hlow:=init_lowcost_values_in_range n 1000000000 (by omega) (by omega)
  have hvis:=initSt_visited_matches_state_zero_repeat n matrix g 1000000000 src hm PreH8
  have hsp_core:
    (naive_C_Rules.IntArray.full row_ptr ((@Zlength Int) ((Znth minIndex matrix __default))) (Znth minIndex matrix __default))
    |-- (naive_C_Rules.IntArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) := by
    rw[Znth_indep matrix minIndex __default [] (by rw[hm.1.1];omega)]
    cancel
  have hsp :
    (naive_C_Rules.IntArray.full row_ptr ((@Zlength Int) ((Znth minIndex matrix __default))) (Znth minIndex matrix __default))
  ** (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex row_ptr matrix)
    |-- (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex row_ptr matrix)
  ** (naive_C_Rules.IntArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) := by
    sep_apply hsp_core
    entailer!
  have hvp := vertex_parent_matches_default_edge_parent n matrix g 1000000000 src hm
  have hp0 : (l_lowcost = ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH16,PreH18,PreH19,PreH20,PreH22,PreH24] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : (((@replace_Znth Int) (minIndex) (1) (l_visited)) = ((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH16,PreH18,PreH19,PreH20,PreH22,PreH24] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH16,PreH18,PreH19,PreH20,PreH22,PreH24] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH16,PreH18,PreH19,PreH20,PreH22,PreH24] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : ((0 : Int) <= minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH16,PreH18,PreH19,PreH20,PreH22,PreH24] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : (minIndex < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH16,PreH18,PreH19,PreH20,PreH22,PreH24] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH16,PreH18,PreH19,PreH20,PreH22,PreH24] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH16,PreH18,PreH19,PreH20,PreH22,PreH24] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp8 : (src = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH16,PreH18,PreH19,PreH20,PreH22,PreH24] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp9 : (2 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH16,PreH18,PreH19,PreH20,PreH22,PreH24] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp10 : (n < INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH16,PreH18,PreH19,PreH20,PreH22,PreH24] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp11 : (prim_input_weight_bound n 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH16,PreH18,PreH19,PreH20,PreH22,PreH24] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp12 : (PrimEnv g src) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH16,PreH18,PreH19,PreH20,PreH22,PreH24] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp13 : (INT_MIN <= min) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH16,PreH18,PreH19,PreH20,PreH22,PreH24] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp14 : (min <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH16,PreH18,PreH19,PreH20,PreH22,PreH24] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp15 : (i = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH16,PreH18,PreH19,PreH20,PreH22,PreH24] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp16 : (minIndex = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH16,PreH18,PreH19,PreH20,PreH22,PreH24] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp17 : (min = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH16,PreH18,PreH19,PreH20,PreH22,PreH24] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((initSt (g) (src)))) (Prim2_loop (g) ((0 : Int))) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH16,PreH18,PreH19,PreH20,PreH22,PreH24] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp19 : (growing_subgraph_state g (initSt (g) (src))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH16,PreH18,PreH19,PreH20,PreH22,PreH24] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp20 : (visited_matches_state g (initSt (g) (src)) ((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH16,PreH18,PreH19,PreH20,PreH22,PreH24] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp21 : ((state_vertex_count ((initSt (g) (src)))) = 1) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH16,PreH18,PreH19,PreH20,PreH22,PreH24] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp22 : (lowcost_sum_matches_state (initSt (g) (src)) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH16,PreH18,PreH19,PreH20,PreH22,PreH24] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp23 : (lowcost_values_in_range 1000000000 ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH16,PreH18,PreH19,PreH20,PreH22,PreH24] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(s), ?_⟩
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor


theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_12_1_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_12_1_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_12_1_boot
  right
  intro matrix g src X n l_visited l_lowcost0 l_vertex_parent l_edge_parent0 s s_after u v i minIndex min PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35
  intro heap hh
  have hm:adjacency_matrix_model n matrix g 1000000000:=PreH6
  have hscan:=scan_matrix_row_prefix_update_zero g matrix 1000000000 s_after minIndex l_lowcost0 l_edge_parent0
  have hsp:
    TT && emp
    |-- emp := by
    try simp only[PreH5,PreH7,PreH17,PreH21,PreH31]
    exact fun _ h=>h.2
  have hp0 : (((@replace_Znth Int) (minIndex) (1) (l_visited)) = ((@replace_Znth Int) (minIndex) (1) ((l_visited)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH7,PreH17,PreH21,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH7,PreH17,PreH21,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : ((0 : Int) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH7,PreH17,PreH21,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : (((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int))) = ((@Znth Int) (minIndex) ((l_lowcost0)) ((0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH7,PreH17,PreH21,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((s_after))) (Prim2_loop (g) ((state_vertex_count (s)))) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH7,PreH17,PreH21,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : (growing_subgraph_state g (s)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH7,PreH17,PreH21,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : (visited_matches_state g (s) (l_visited)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH7,PreH17,PreH21,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : ((state_vertex_count ((s))) = (state_vertex_count (s))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH7,PreH17,PreH21,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp8 : (selected_edges_match_state g (0 : Int) (s) (l_edge_parent0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH7,PreH17,PreH21,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp9 : (lowcost_parent_match g (s) (l_lowcost0) (l_edge_parent0) 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH7,PreH17,PreH21,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp10 : (selected_parent_edge_is_min_cut_edge g (s) (l_edge_parent0) minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH7,PreH17,PreH21,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp11 : (selected_parent_pair g (s) (l_edge_parent0) minIndex (u) (v)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH7,PreH17,PreH21,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp12 : (selected_parent_add_to_mst g (s) (s_after) (l_edge_parent0) minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH7,PreH17,PreH21,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp13 : (growing_subgraph_state g (s_after)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH7,PreH17,PreH21,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp14 : (visited_matches_state g (s_after) ((@replace_Znth Int) (minIndex) (1) ((l_visited)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH7,PreH17,PreH21,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp15 : ((state_vertex_count ((s_after))) = ((state_vertex_count (s)) + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH7,PreH17,PreH21,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp16 : (selected_edges_match_state g (0 : Int) (s_after) (l_edge_parent0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH7,PreH17,PreH21,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp17 : (lowcost_sum_matches_state (s_after) (l_lowcost0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH7,PreH17,PreH21,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp18 : (lowcost_values_in_range 1000000000 (l_lowcost0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH7,PreH17,PreH21,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp19 : (scan_matrix_row_prefix_update g matrix 1000000000 (s_after) minIndex (0 : Int) (l_lowcost0) (l_edge_parent0) l_lowcost0 (l_edge_parent0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH7,PreH17,PreH21,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp20 : (lowcost_sum_matches_state (s_after) l_lowcost0) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH7,PreH17,PreH21,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp21 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH7,PreH17,PreH21,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp22 : ((0 : Int) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH7,PreH17,PreH21,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(l_edge_parent0),(l_edge_parent0),(s),(s_after),(u),(v), ?_⟩
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor
  all_goals first
    | (simpa only [PreH7] using PreH35)

theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_12_2_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_12_2_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_12_2_boot
  right
  intro matrix g src X n l_visited l_lowcost0 l_vertex_parent l_edge_parent0 s s_after i minIndex min PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29
  intro heap hh
  have hm:adjacency_matrix_model n matrix g 1000000000:=PreH6
  have hrow0:Zlength (Znth 0 matrix [])=n:=by simpa only[PreH16] using PreH5
  have hcount:=initSt_state_vertex_count g 0
  have hscan:=scan_matrix_row_prefix_update_zero g matrix 1000000000 s_after minIndex l_lowcost0 l_edge_parent0
  have hsp:
    TT && emp
    |-- emp := by
    try simp only[PreH5,PreH7,PreH15,PreH16,PreH17,PreH18,PreH22,PreH25,PreH26,PreH28,hrow0]
    exact fun _ h=>h.2
  have hp0 : (((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (n)))) = ((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int)))))))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH7,PreH15,PreH16,PreH17,PreH18,PreH22,PreH25,PreH26,PreH28,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH7,PreH15,PreH16,PreH17,PreH18,PreH22,PreH25,PreH26,PreH28,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : ((0 : Int) <= ((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int)))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH7,PreH15,PreH16,PreH17,PreH18,PreH22,PreH25,PreH26,PreH28,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((initSt (g) ((0 : Int))))) (Prim2_loop (g) ((0 : Int))) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH7,PreH15,PreH16,PreH17,PreH18,PreH22,PreH25,PreH26,PreH28,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : (growing_subgraph_state g (initSt (g) ((0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH7,PreH15,PreH16,PreH17,PreH18,PreH22,PreH25,PreH26,PreH28,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : (visited_matches_state g (initSt (g) ((0 : Int))) ((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int)))))))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH7,PreH15,PreH16,PreH17,PreH18,PreH22,PreH25,PreH26,PreH28,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : ((state_vertex_count ((initSt (g) ((0 : Int))))) = 1) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH7,PreH15,PreH16,PreH17,PreH18,PreH22,PreH25,PreH26,PreH28,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : (lowcost_sum_matches_state (initSt (g) ((0 : Int))) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int)))))))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH7,PreH15,PreH16,PreH17,PreH18,PreH22,PreH25,PreH26,PreH28,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp8 : (lowcost_values_in_range 1000000000 ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int)))))))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH7,PreH15,PreH16,PreH17,PreH18,PreH22,PreH25,PreH26,PreH28,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp9 : (scan_matrix_row_prefix_update g matrix 1000000000 (initSt (g) ((0 : Int))) (0 : Int) (0 : Int) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int))))))))) (default_edge_list (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int))))))) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) (l_edge_parent0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH7,PreH15,PreH16,PreH17,PreH18,PreH22,PreH25,PreH26,PreH28,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp10 : (lowcost_sum_matches_state (initSt (g) ((0 : Int))) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH7,PreH15,PreH16,PreH17,PreH18,PreH22,PreH25,PreH26,PreH28,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp11 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH7,PreH15,PreH16,PreH17,PreH18,PreH22,PreH25,PreH26,PreH28,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp12 : ((0 : Int) <= ((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int)))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH7,PreH15,PreH16,PreH17,PreH18,PreH22,PreH25,PreH26,PreH28,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(l_edge_parent0),(s), ?_⟩
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor
  all_goals first
    | (simpa only [PreH7,PreH26,PreH27] using PreH29)

theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_13_1_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_13_1_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_13_1_boot
  right
  intro matrix g src X n l_visited l_lowcost0 l_lowcost l_vertex_parent l_edge_parent0 l_edge_parent s s_after u v j i minIndex min PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42
  intro heap hh
  have hm:adjacency_matrix_model n matrix g 1000000000:=PreH10
  have hsp:
    TT && emp
    |-- emp := by
    try simp only[PreH9,PreH11,PreH21,PreH25,PreH33]
    exact fun _ h=>h.2
  have hrowlen := hm.1.2 minIndex (by omega)
  have hjvalid := adjacency_matrix_vertex_in_graph n matrix g 1000000000 j hm (by omega)
  have hparentbound := (PreH38 j hjvalid).1
  have hparentdefault := Znth_indep l_vertex_parent j (-1) 0 hparentbound
  have hp0 : (((@Znth Int) (j) (l_lowcost) ((0 : Int))) = (Znth j l_lowcost (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH21,PreH25,PreH33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int))) = (Znth j ((@replace_Znth Int) (minIndex) (1) (l_visited)) (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH21,PreH25,PreH33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))) = (Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH21,PreH25,PreH33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : ((Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int)) = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH21,PreH25,PreH33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : (((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int))) = ((@Znth Int) (minIndex) ((l_lowcost0)) ((0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH21,PreH25,PreH33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((s_after))) (Prim2_loop (g) ((state_vertex_count (s)))) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH21,PreH25,PreH33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : (growing_subgraph_state g (s)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH21,PreH25,PreH33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : (visited_matches_state g (s) l_visited) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH21,PreH25,PreH33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp8 : ((state_vertex_count ((s))) = (state_vertex_count (s))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH21,PreH25,PreH33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp9 : (selected_edges_match_state g (0 : Int) (s) (l_edge_parent0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH21,PreH25,PreH33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp10 : (lowcost_parent_match g (s) (l_lowcost0) (l_edge_parent0) 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH21,PreH25,PreH33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp11 : (selected_parent_edge_is_min_cut_edge g (s) (l_edge_parent0) minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH21,PreH25,PreH33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp12 : (selected_parent_pair g (s) (l_edge_parent0) minIndex (u) (v)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH21,PreH25,PreH33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp13 : (selected_parent_add_to_mst g (s) (s_after) (l_edge_parent0) minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH21,PreH25,PreH33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp14 : (growing_subgraph_state g (s_after)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH21,PreH25,PreH33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp15 : (visited_matches_state g (s_after) ((@replace_Znth Int) (minIndex) (1) (l_visited))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH21,PreH25,PreH33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp16 : ((state_vertex_count ((s_after))) = ((state_vertex_count (s)) + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH21,PreH25,PreH33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp17 : (selected_edges_match_state g (0 : Int) (s_after) (l_edge_parent0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH21,PreH25,PreH33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp18 : (lowcost_sum_matches_state (s_after) (l_lowcost0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH21,PreH25,PreH33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp19 : (lowcost_values_in_range 1000000000 (l_lowcost0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH21,PreH25,PreH33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp20 : (scan_matrix_row_prefix_update g matrix 1000000000 (s_after) minIndex j (l_lowcost0) (l_edge_parent0) l_lowcost (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH21,PreH25,PreH33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp21 : (lowcost_sum_matches_state (s_after) l_lowcost) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH21,PreH25,PreH33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(l_edge_parent0),(l_edge_parent),(s),(s_after),(u),(v), ?_⟩
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor
  all_goals (try simpa only [PreH11] using PreH38)
  all_goals first
    | (simpa only [PreH11] using PreH38)

theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_13_2_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_13_2_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_13_2_boot
  right
  intro matrix g src X n graph l_visited l_lowcost0 l_lowcost l_vertex_parent l_edge_parent0 l_edge_parent s s_after row_ptr j i minIndex min visited lowcost vertex_parent PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37
  intro heap hh
  have hm:adjacency_matrix_model n matrix g 1000000000:=PreH10
  have hsp_core:
    (naive_C_Rules.IntArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (naive_C_Rules.IntArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
    |-- (naive_C_Rules.IntArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n)))))
  ** (naive_C_Rules.IntArray.missing_i lowcost j (0 : Int) n (l_lowcost)) := by
    try simp only[PreH9,PreH11,PreH19,PreH20,PreH21,PreH22,PreH26,PreH29,PreH30,PreH31]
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
  have hrowlen := hm.1.2 minIndex (by omega)
  have hjvalid := adjacency_matrix_vertex_in_graph n matrix g 1000000000 j hm (by omega)
  have hparentbound := (PreH33 j hjvalid).1
  have hparentdefault := Znth_indep l_vertex_parent j (-1) 0 hparentbound
  have hp0 : (((@Znth Int) (j) ((l_lowcost)) ((0 : Int))) = (Znth j l_lowcost (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH19,PreH20,PreH21,PreH22,PreH26,PreH29,PreH30,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n))))) ((0 : Int))) = (Znth j ((@replace_Znth Int) (minIndex) (1) (l_visited)) (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH19,PreH20,PreH21,PreH22,PreH26,PreH29,PreH30,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int))) = (Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH19,PreH20,PreH21,PreH22,PreH26,PreH29,PreH30,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : ((Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int)) = ((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH19,PreH20,PreH21,PreH22,PreH26,PreH29,PreH30,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : ((Znth j ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))) (0 : Int)) ≠ 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH19,PreH20,PreH21,PreH22,PreH26,PreH29,PreH30,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : ((0 : Int) <= j) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH19,PreH20,PreH21,PreH22,PreH26,PreH29,PreH30,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : (j < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH19,PreH20,PreH21,PreH22,PreH26,PreH29,PreH30,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH19,PreH20,PreH21,PreH22,PreH26,PreH29,PreH30,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp8 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH19,PreH20,PreH21,PreH22,PreH26,PreH29,PreH30,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp9 : ((0 : Int) <= minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH19,PreH20,PreH21,PreH22,PreH26,PreH29,PreH30,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp10 : (minIndex < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH19,PreH20,PreH21,PreH22,PreH26,PreH29,PreH30,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp11 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH19,PreH20,PreH21,PreH22,PreH26,PreH29,PreH30,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp12 : (src = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH19,PreH20,PreH21,PreH22,PreH26,PreH29,PreH30,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp13 : (2 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH19,PreH20,PreH21,PreH22,PreH26,PreH29,PreH30,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp14 : (n < INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH19,PreH20,PreH21,PreH22,PreH26,PreH29,PreH30,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp15 : (prim_input_weight_bound n 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH19,PreH20,PreH21,PreH22,PreH26,PreH29,PreH30,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp16 : (PrimEnv g src) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH19,PreH20,PreH21,PreH22,PreH26,PreH29,PreH30,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp17 : (i = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH19,PreH20,PreH21,PreH22,PreH26,PreH29,PreH30,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp18 : (minIndex = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH19,PreH20,PreH21,PreH22,PreH26,PreH29,PreH30,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp19 : (min = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH19,PreH20,PreH21,PreH22,PreH26,PreH29,PreH30,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp20 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((initSt (g) (src)))) (Prim2_loop (g) ((0 : Int))) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH19,PreH20,PreH21,PreH22,PreH26,PreH29,PreH30,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp21 : (growing_subgraph_state g (initSt (g) (src))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH19,PreH20,PreH21,PreH22,PreH26,PreH29,PreH30,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp22 : (visited_matches_state g (initSt (g) (src)) ((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH19,PreH20,PreH21,PreH22,PreH26,PreH29,PreH30,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp23 : ((state_vertex_count ((initSt (g) (src)))) = 1) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH19,PreH20,PreH21,PreH22,PreH26,PreH29,PreH30,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp24 : (lowcost_sum_matches_state (initSt (g) (src)) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH19,PreH20,PreH21,PreH22,PreH26,PreH29,PreH30,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp25 : (lowcost_values_in_range 1000000000 ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH19,PreH20,PreH21,PreH22,PreH26,PreH29,PreH30,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp26 : (scan_matrix_row_prefix_update g matrix 1000000000 (initSt (g) (src)) minIndex j ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) (default_edge_list (n)) (l_lowcost) (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH19,PreH20,PreH21,PreH22,PreH26,PreH29,PreH30,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp27 : (lowcost_sum_matches_state (initSt (g) (src)) (l_lowcost)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH19,PreH20,PreH21,PreH22,PreH26,PreH29,PreH30,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp28 : (lowcost_values_in_range 1000000000 (l_lowcost)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH19,PreH20,PreH21,PreH22,PreH26,PreH29,PreH30,PreH31] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(l_lowcost),(l_vertex_parent),(l_edge_parent),(s), ?_⟩
  have hsp_full :
    (naive_C_Rules.IntArray.missing_i vertex_parent j (0 : Int) n l_vertex_parent)
      ** (naive_C_Rules.IntArray.missing_i lowcost j (0 : Int) n l_lowcost)
      ** (naive_C_Rules.IntArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
      ** (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex row_ptr matrix)
    |-- (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex row_ptr matrix)
      ** (naive_C_Rules.IntArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n)))))
      ** (naive_C_Rules.IntArray.missing_i lowcost j (0 : Int) n l_lowcost)
      ** (naive_C_Rules.IntArray.missing_i vertex_parent j (0 : Int) n l_vertex_parent) := by
    sep_apply hsp
    cancel
  have hsp_result := hsp_full heap hh
  repeat' first | assumption | constructor
  all_goals (try simpa only [PreH11] using PreH33)
  all_goals first
    | (simpa only [PreH11,PreH30] using PreH33)

theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_14_3_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_14_3_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_14_3_boot
  right
  intro matrix g src X n graph l_visited l_lowcost0 l_lowcost l_vertex_parent l_edge_parent0 l_edge_parent s s_after w minIndex j i min selected_row visited lowcost vertex_parent PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42
  intro heap hh
  have hm:adjacency_matrix_model n matrix g 1000000000:=PreH19
  have hrow:=hm.1.2 minIndex (by omega)
  have hvj:=adjacency_matrix_vertex_in_graph n matrix g 1000000000 j hm (by omega)
  have hrow0:Zlength (Znth 0 matrix [])=n:=by simpa only[PreH27] using hrow
  have hstep:=scan_one_matrix_neighbor_update_skip g matrix 1000000000 s_after minIndex j l_lowcost l_edge_parent (Or.inr (Or.inr (by simpa only[matrix_entry,←PreH11] using PreH9)))
  have hscan:=scan_matrix_row_prefix_update_snoc g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent (l_lowcost) (l_edge_parent) (by omega) PreH39 hstep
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
    try simp only[PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0]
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
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : ((j + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : ((0 : Int) <= minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : (minIndex < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp8 : (src = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp9 : (2 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp10 : (n < INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp11 : (prim_input_weight_bound n 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp12 : (PrimEnv g src) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp13 : (INT_MIN <= min) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp14 : (min <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp15 : (i = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp16 : (minIndex = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp17 : (min = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((initSt (g) (src)))) (Prim2_loop (g) ((0 : Int))) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp19 : (growing_subgraph_state g (initSt (g) (src))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp20 : (visited_matches_state g (initSt (g) (src)) ((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp21 : ((state_vertex_count ((initSt (g) (src)))) = 1) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp22 : (lowcost_sum_matches_state (initSt (g) (src)) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp23 : (lowcost_values_in_range 1000000000 ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp24 : (scan_matrix_row_prefix_update g matrix 1000000000 (initSt (g) (src)) minIndex (j + 1) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) (default_edge_list (n)) (l_lowcost) (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp25 : (lowcost_sum_matches_state (initSt (g) (src)) (l_lowcost)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp26 : (lowcost_values_in_range 1000000000 (l_lowcost)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp27 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp28 : ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(l_lowcost),(l_vertex_parent),(l_edge_parent),(s), ?_⟩
  have hsp_full :
    (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
      ** (naive_C_Rules.IntArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
      ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
      ** (naive_C_Rules.IntArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
      ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
      ** (naive_C_Rules.IntArray.missing_i lowcost j (0 : Int) n l_lowcost)
      ** (((lowcost + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_lowcost) ((0 : Int)))))
      ** (naive_C_Rules.IntArray.missing_i vertex_parent j (0 : Int) n l_vertex_parent)
      ** (((vertex_parent + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_vertex_parent) ((-1)))))
    |-- (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
      ** (naive_C_Rules.IntArray.full selected_row ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
      ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n)))))
      ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
      ** (naive_C_Rules.IntArray.full vertex_parent n l_vertex_parent) := by
    sep_apply (merge_int vertex_parent j n (Znth j l_vertex_parent (-1)) l_vertex_parent (by omega))
    rw [replace_Znth_Znth]
    sep_apply hsp
    cancel
  have hsp_result := hsp_full heap hh
  repeat' first | assumption | constructor
  all_goals (try simpa only [PreH20] using PreH40)
  all_goals first
    | (simpa only [PreH20,PreH37] using PreH40)

theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_14_4_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_14_4_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_14_4_boot
  right
  intro matrix g src X n graph l_visited l_lowcost0 l_lowcost l_vertex_parent l_edge_parent0 l_edge_parent s s_after u v w minIndex j i min selected_row visited lowcost vertex_parent PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47
  intro heap hh
  have hm:adjacency_matrix_model n matrix g 1000000000:=PreH19
  have hrow:=hm.1.2 minIndex (by omega)
  have hvj:=adjacency_matrix_vertex_in_graph n matrix g 1000000000 j hm (by omega)
  have hvmin:=adjacency_matrix_vertex_in_graph n matrix g 1000000000 minIndex hm (by omega)
  have hminlen:=PreH34.1 minIndex hvmin
  have hminval:=PreH43 minIndex hminlen.1
  have hstep:=scan_one_matrix_neighbor_update_skip g matrix 1000000000 s_after minIndex j l_lowcost l_edge_parent (Or.inr (Or.inr (by simpa only[matrix_entry,←PreH11] using PreH9)))
  have hscan:=scan_matrix_row_prefix_update_snoc g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent (l_lowcost) (l_edge_parent) (by omega) PreH44 hstep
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
    try simp only[PreH11,PreH20,PreH28,PreH32,PreH40]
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
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : ((j + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : ((0 : Int) <= minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : (minIndex < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp8 : (src = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp9 : (2 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp10 : (n < INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp11 : (prim_input_weight_bound n 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp12 : (PrimEnv g src) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp13 : (INT_MIN <= min) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp14 : (min <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp15 : (1 <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp16 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp17 : (min = ((@Znth Int) (minIndex) ((l_lowcost0)) ((0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((s_after))) (Prim2_loop (g) (i)) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp19 : (growing_subgraph_state g (s)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp20 : (visited_matches_state g (s) (l_visited)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp21 : ((state_vertex_count ((s))) = i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp22 : (selected_edges_match_state g src (s) (l_edge_parent0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp23 : (lowcost_parent_match g (s) (l_lowcost0) (l_edge_parent0) 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp24 : (selected_parent_edge_is_min_cut_edge g (s) (l_edge_parent0) minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp25 : (selected_parent_pair g (s) (l_edge_parent0) minIndex (u) (v)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp26 : (selected_parent_add_to_mst g (s) (s_after) (l_edge_parent0) minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp27 : (growing_subgraph_state g (s_after)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp28 : (visited_matches_state g (s_after) ((@replace_Znth Int) (minIndex) (1) ((l_visited)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp29 : ((state_vertex_count ((s_after))) = (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp30 : (selected_edges_match_state g src (s_after) (l_edge_parent0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp31 : (lowcost_sum_matches_state (s_after) (l_lowcost0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp32 : (lowcost_values_in_range 1000000000 (l_lowcost0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp33 : (scan_matrix_row_prefix_update g matrix 1000000000 (s_after) minIndex (j + 1) (l_lowcost0) (l_edge_parent0) (l_lowcost) (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp34 : (lowcost_sum_matches_state (s_after) (l_lowcost)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp35 : (lowcost_values_in_range 1000000000 (l_lowcost)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp36 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp37 : ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(l_visited),(l_lowcost0),(l_lowcost),(l_vertex_parent),(l_edge_parent0),(l_edge_parent),(s),(s_after),(u),(v), ?_⟩
  have hsp_full :
    (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
      ** (naive_C_Rules.IntArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
      ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
      ** (naive_C_Rules.IntArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
      ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
      ** (naive_C_Rules.IntArray.missing_i lowcost j (0 : Int) n l_lowcost)
      ** (((lowcost + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_lowcost) ((0 : Int)))))
      ** (naive_C_Rules.IntArray.missing_i vertex_parent j (0 : Int) n l_vertex_parent)
      ** (((vertex_parent + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_vertex_parent) ((-1)))))
    |-- (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
      ** (naive_C_Rules.IntArray.full selected_row ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
      ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
      ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
      ** (naive_C_Rules.IntArray.full vertex_parent n l_vertex_parent) := by
    sep_apply (merge_int vertex_parent j n (Znth j l_vertex_parent (-1)) l_vertex_parent (by omega))
    rw [replace_Znth_Znth]
    sep_apply hsp
    cancel
  have hsp_result := hsp_full heap hh
  repeat' first | assumption | constructor
  all_goals (try simpa only [PreH20] using PreH45)
  all_goals first
    | (simpa only [PreH20] using PreH45)

theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_14_5_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_14_5_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_14_5_boot
  right
  intro matrix g src X n graph l_visited l_lowcost0 l_lowcost l_vertex_parent l_edge_parent0 l_edge_parent s s_after u v w minIndex j i min selected_row visited lowcost vertex_parent PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46
  intro heap hh
  have hm:adjacency_matrix_model n matrix g 1000000000:=PreH18
  have hrow:=hm.1.2 minIndex (by omega)
  have hvj:=adjacency_matrix_vertex_in_graph n matrix g 1000000000 j hm (by omega)
  have hvmin:=adjacency_matrix_vertex_in_graph n matrix g 1000000000 minIndex hm (by omega)
  have hminlen:=PreH33.1 minIndex hvmin
  have hminval:=PreH42 minIndex hminlen.1
  have hstep:=scan_one_matrix_neighbor_update_skip g matrix 1000000000 s_after minIndex j l_lowcost l_edge_parent (Or.inl ((PreH38 j hvj).mp PreH9))
  have hscan:=scan_matrix_row_prefix_update_snoc g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent (l_lowcost) (l_edge_parent) (by omega) PreH43 hstep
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
    try simp only[PreH10,PreH19,PreH27,PreH31,PreH39]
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
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH27,PreH31,PreH39] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : ((j + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH27,PreH31,PreH39] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH27,PreH31,PreH39] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH27,PreH31,PreH39] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : ((0 : Int) <= minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH27,PreH31,PreH39] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : (minIndex < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH27,PreH31,PreH39] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH27,PreH31,PreH39] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH27,PreH31,PreH39] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp8 : (src = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH27,PreH31,PreH39] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp9 : (2 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH27,PreH31,PreH39] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp10 : (n < INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH27,PreH31,PreH39] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp11 : (prim_input_weight_bound n 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH27,PreH31,PreH39] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp12 : (PrimEnv g src) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH27,PreH31,PreH39] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp13 : (INT_MIN <= min) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH27,PreH31,PreH39] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp14 : (min <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH27,PreH31,PreH39] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp15 : (1 <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH27,PreH31,PreH39] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp16 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH27,PreH31,PreH39] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp17 : (min = ((@Znth Int) (minIndex) ((l_lowcost0)) ((0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH27,PreH31,PreH39] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((s_after))) (Prim2_loop (g) (i)) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH27,PreH31,PreH39] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp19 : (growing_subgraph_state g (s)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH27,PreH31,PreH39] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp20 : (visited_matches_state g (s) (l_visited)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH27,PreH31,PreH39] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp21 : ((state_vertex_count ((s))) = i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH27,PreH31,PreH39] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp22 : (selected_edges_match_state g src (s) (l_edge_parent0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH27,PreH31,PreH39] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp23 : (lowcost_parent_match g (s) (l_lowcost0) (l_edge_parent0) 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH27,PreH31,PreH39] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp24 : (selected_parent_edge_is_min_cut_edge g (s) (l_edge_parent0) minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH27,PreH31,PreH39] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp25 : (selected_parent_pair g (s) (l_edge_parent0) minIndex (u) (v)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH27,PreH31,PreH39] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp26 : (selected_parent_add_to_mst g (s) (s_after) (l_edge_parent0) minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH27,PreH31,PreH39] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp27 : (growing_subgraph_state g (s_after)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH27,PreH31,PreH39] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp28 : (visited_matches_state g (s_after) ((@replace_Znth Int) (minIndex) (1) ((l_visited)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH27,PreH31,PreH39] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp29 : ((state_vertex_count ((s_after))) = (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH27,PreH31,PreH39] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp30 : (selected_edges_match_state g src (s_after) (l_edge_parent0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH27,PreH31,PreH39] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp31 : (lowcost_sum_matches_state (s_after) (l_lowcost0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH27,PreH31,PreH39] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp32 : (lowcost_values_in_range 1000000000 (l_lowcost0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH27,PreH31,PreH39] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp33 : (scan_matrix_row_prefix_update g matrix 1000000000 (s_after) minIndex (j + 1) (l_lowcost0) (l_edge_parent0) (l_lowcost) (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH27,PreH31,PreH39] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp34 : (lowcost_sum_matches_state (s_after) (l_lowcost)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH27,PreH31,PreH39] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp35 : (lowcost_values_in_range 1000000000 (l_lowcost)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH27,PreH31,PreH39] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp36 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH27,PreH31,PreH39] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp37 : ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH27,PreH31,PreH39] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(l_visited),(l_lowcost0),(l_lowcost),(l_vertex_parent),(l_edge_parent0),(l_edge_parent),(s),(s_after),(u),(v), ?_⟩
  have hsp_full :
    (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
      ** (naive_C_Rules.IntArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
      ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
      ** (naive_C_Rules.IntArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
      ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
      ** (naive_C_Rules.IntArray.missing_i lowcost j (0 : Int) n l_lowcost)
      ** (((lowcost + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_lowcost) ((0 : Int)))))
      ** (naive_C_Rules.IntArray.missing_i vertex_parent j (0 : Int) n l_vertex_parent)
      ** (((vertex_parent + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_vertex_parent) ((-1)))))
    |-- (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
      ** (naive_C_Rules.IntArray.full selected_row ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
      ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
      ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
      ** (naive_C_Rules.IntArray.full vertex_parent n l_vertex_parent) := by
    sep_apply (merge_int vertex_parent j n (Znth j l_vertex_parent (-1)) l_vertex_parent (by omega))
    rw [replace_Znth_Znth]
    sep_apply hsp
    cancel
  have hsp_result := hsp_full heap hh
  repeat' first | assumption | constructor
  all_goals (try simpa only [PreH19] using PreH44)
  all_goals first
    | (simpa only [PreH19] using PreH44)

theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_14_7_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_14_7_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_14_7_boot
  right
  intro matrix g src X n l_visited l_lowcost0 l_lowcost l_vertex_parent l_edge_parent0 l_edge_parent s s_after u v j i minIndex min PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42
  intro heap hh
  have hm:adjacency_matrix_model n matrix g 1000000000:=PreH10
  have hrow:=hm.1.2 minIndex (by omega)
  have hvj:=adjacency_matrix_vertex_in_graph n matrix g 1000000000 j hm (by omega)
  have hvmin:=adjacency_matrix_vertex_in_graph n matrix g 1000000000 minIndex hm (by omega)
  have hminlen:=PreH27.1 minIndex hvmin
  have hminval:=PreH36 minIndex hminlen.1
  have hstep:=scan_one_matrix_neighbor_update_skip g matrix 1000000000 s_after minIndex j l_lowcost l_edge_parent (Or.inr (Or.inl PreH1))
  have hscan:=scan_matrix_row_prefix_update_snoc g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent (l_lowcost) (l_edge_parent) (by omega) PreH37 hstep
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (((@replace_Znth Int) (minIndex) (1) (l_visited)) = ((@replace_Znth Int) (minIndex) (1) ((l_visited)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH21,PreH25,PreH33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH21,PreH25,PreH33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH21,PreH25,PreH33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : (((@Znth Int) (minIndex) (l_lowcost0) ((0 : Int))) = ((@Znth Int) (minIndex) ((l_lowcost0)) ((0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH21,PreH25,PreH33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((s_after))) (Prim2_loop (g) ((state_vertex_count (s)))) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH21,PreH25,PreH33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : (growing_subgraph_state g (s)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH21,PreH25,PreH33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : (visited_matches_state g (s) (l_visited)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH21,PreH25,PreH33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : ((state_vertex_count ((s))) = (state_vertex_count (s))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH21,PreH25,PreH33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp8 : (selected_edges_match_state g (0 : Int) (s) (l_edge_parent0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH21,PreH25,PreH33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp9 : (lowcost_parent_match g (s) (l_lowcost0) (l_edge_parent0) 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH21,PreH25,PreH33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp10 : (selected_parent_edge_is_min_cut_edge g (s) (l_edge_parent0) minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH21,PreH25,PreH33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp11 : (selected_parent_pair g (s) (l_edge_parent0) minIndex (u) (v)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH21,PreH25,PreH33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp12 : (selected_parent_add_to_mst g (s) (s_after) (l_edge_parent0) minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH21,PreH25,PreH33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp13 : (growing_subgraph_state g (s_after)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH21,PreH25,PreH33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp14 : (visited_matches_state g (s_after) ((@replace_Znth Int) (minIndex) (1) ((l_visited)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH21,PreH25,PreH33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp15 : ((state_vertex_count ((s_after))) = ((state_vertex_count (s)) + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH21,PreH25,PreH33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp16 : (selected_edges_match_state g (0 : Int) (s_after) (l_edge_parent0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH21,PreH25,PreH33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp17 : (lowcost_sum_matches_state (s_after) (l_lowcost0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH21,PreH25,PreH33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp18 : (lowcost_values_in_range 1000000000 (l_lowcost0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH21,PreH25,PreH33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp19 : (scan_matrix_row_prefix_update g matrix 1000000000 (s_after) minIndex (j + 1) (l_lowcost0) (l_edge_parent0) l_lowcost (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH21,PreH25,PreH33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp20 : (lowcost_sum_matches_state (s_after) l_lowcost) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH21,PreH25,PreH33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp21 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH21,PreH25,PreH33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp22 : ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH21,PreH25,PreH33] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(l_edge_parent0),(l_edge_parent),(s),(s_after),(u),(v), ?_⟩
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor
  all_goals (try simpa only [PreH11] using PreH38)
  all_goals first
    | (simpa only [PreH11] using PreH38)

theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_14_8_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_14_8_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_14_8_boot
  right
  intro matrix g src X n l_visited l_lowcost0 l_lowcost l_vertex_parent l_edge_parent0 l_edge_parent s s_after j i minIndex min PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37
  intro heap hh
  have hm:adjacency_matrix_model n matrix g 1000000000:=PreH10
  have hrow:=hm.1.2 minIndex (by omega)
  have hvj:=adjacency_matrix_vertex_in_graph n matrix g 1000000000 j hm (by omega)
  have hrow0:Zlength (Znth 0 matrix [])=n:=by simpa only[PreH20] using hrow
  have hstep:=scan_one_matrix_neighbor_update_skip g matrix 1000000000 s_after minIndex j l_lowcost l_edge_parent (Or.inr (Or.inl PreH1))
  have hscan:=scan_matrix_row_prefix_update_snoc g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent (l_lowcost) (l_edge_parent) (by omega) PreH32 hstep
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (n)))) = ((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int)))))))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH19,PreH20,PreH21,PreH22,PreH26,PreH29,PreH30,PreH31,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH19,PreH20,PreH21,PreH22,PreH26,PreH29,PreH30,PreH31,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int)))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH19,PreH20,PreH21,PreH22,PreH26,PreH29,PreH30,PreH31,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((initSt (g) ((0 : Int))))) (Prim2_loop (g) ((0 : Int))) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH19,PreH20,PreH21,PreH22,PreH26,PreH29,PreH30,PreH31,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : (growing_subgraph_state g (initSt (g) ((0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH19,PreH20,PreH21,PreH22,PreH26,PreH29,PreH30,PreH31,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : (visited_matches_state g (initSt (g) ((0 : Int))) ((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int)))))))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH19,PreH20,PreH21,PreH22,PreH26,PreH29,PreH30,PreH31,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : ((state_vertex_count ((initSt (g) ((0 : Int))))) = 1) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH19,PreH20,PreH21,PreH22,PreH26,PreH29,PreH30,PreH31,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : (lowcost_sum_matches_state (initSt (g) ((0 : Int))) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int)))))))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH19,PreH20,PreH21,PreH22,PreH26,PreH29,PreH30,PreH31,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp8 : (lowcost_values_in_range 1000000000 ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int)))))))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH19,PreH20,PreH21,PreH22,PreH26,PreH29,PreH30,PreH31,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp9 : (scan_matrix_row_prefix_update g matrix 1000000000 (initSt (g) ((0 : Int))) (0 : Int) (j + 1) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int))))))))) (default_edge_list (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int))))))) l_lowcost (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH19,PreH20,PreH21,PreH22,PreH26,PreH29,PreH30,PreH31,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp10 : (lowcost_sum_matches_state (initSt (g) ((0 : Int))) l_lowcost) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH19,PreH20,PreH21,PreH22,PreH26,PreH29,PreH30,PreH31,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp11 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH19,PreH20,PreH21,PreH22,PreH26,PreH29,PreH30,PreH31,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp12 : ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (matrix) ((@List.nil Int)))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH9,PreH11,PreH19,PreH20,PreH21,PreH22,PreH26,PreH29,PreH30,PreH31,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(l_edge_parent),(s), ?_⟩
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor
  all_goals (try simpa only [PreH11] using PreH33)
  all_goals first
    | (simpa only [PreH11,PreH30] using PreH33)

theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_15_1_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_15_1_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_15_1_boot
  right
  intro matrix g src X n graph l_visited l_lowcost0 l_lowcost l_vertex_parent l_edge_parent0 l_edge_parent s s_after u v row_ptr j i minIndex min PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hm:adjacency_matrix_model n matrix g 1000000000:=PreH9
  have hj:j=n:=by omega
  have hfull:scan_matrix_row_full_update n g matrix 1000000000 s_after minIndex l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent:=by
    simpa only[hj] using PreH36
  have hmatch:=scan_matrix_row_full_update_lowcost_parent_match_after_add n matrix g 1000000000 s s_after l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent minIndex hm PreH26 PreH29 hfull
  have hselected0:=PreH33
  have hb:=PreH26.1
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
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH20,PreH24,PreH32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : (j = n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH20,PreH24,PreH32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH20,PreH24,PreH32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH20,PreH24,PreH32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : ((0 : Int) <= minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH20,PreH24,PreH32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : (minIndex < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH20,PreH24,PreH32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : (src = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH20,PreH24,PreH32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : (2 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH20,PreH24,PreH32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp8 : (n < INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH20,PreH24,PreH32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp9 : (prim_input_weight_bound n 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH20,PreH24,PreH32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp10 : (PrimEnv g src) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH20,PreH24,PreH32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp11 : (1 <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH20,PreH24,PreH32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp12 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH20,PreH24,PreH32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp13 : ((i = (0 : Int)) -> (min = (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH20,PreH24,PreH32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp14 : (((1 <= i) ∧ (i < n)) -> (min = ((@Znth Int) (minIndex) ((l_lowcost0)) ((0 : Int))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH20,PreH24,PreH32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp15 : (INT_MIN <= min) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH20,PreH24,PreH32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp16 : (min <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH20,PreH24,PreH32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp17 : (growing_subgraph_state g (s_after)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH20,PreH24,PreH32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp18 : (visited_matches_state g (s_after) ((@replace_Znth Int) (minIndex) (1) ((l_visited)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH20,PreH24,PreH32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp19 : ((state_vertex_count ((s_after))) = (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH20,PreH24,PreH32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp20 : (selected_edges_match_state g src (s_after) (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH20,PreH24,PreH32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp21 : (scan_matrix_row_full_update n g matrix 1000000000 (s_after) minIndex (l_lowcost0) (l_edge_parent0) l_lowcost (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH20,PreH24,PreH32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp22 : (lowcost_parent_match g (s_after) l_lowcost (l_edge_parent) 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH20,PreH24,PreH32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp23 : (lowcost_sum_matches_state (s_after) l_lowcost) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH20,PreH24,PreH32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp24 : (lowcost_values_in_range 1000000000 l_lowcost) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH20,PreH24,PreH32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp25 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((s_after))) (Prim2_loop (g) (i)) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH20,PreH24,PreH32] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(l_visited),(l_lowcost0),(l_edge_parent0),(l_edge_parent),(s_after), ?_⟩
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor
  all_goals (try simpa only [PreH10] using PreH37)
  all_goals first
    | (simpa only [PreH10] using PreH37)

theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_15_2_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_15_2_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_15_2_boot
  right
  intro matrix g src X n graph l_visited l_lowcost0 l_lowcost l_vertex_parent l_edge_parent0 l_edge_parent s s_after row_ptr j i minIndex min PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hm:adjacency_matrix_model n matrix g 1000000000:=PreH9
  have hj:j=n:=by omega
  have hfull:scan_matrix_row_full_update n g matrix 1000000000 s_after minIndex l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent:=by
    simpa only[hj] using PreH31
  have hinit:scan_matrix_row_full_update n g matrix 1000000000 (initSt g src) src (replace_Znth src 0 (repeat_Z 1000000000 n)) (default_edge_list n) l_lowcost l_edge_parent:=by
    simpa only[PreH10,PreH19,PreH21,PreH28,PreH29] using hfull
  have hmatch:=scan_matrix_row_full_update_lowcost_parent_match_init n matrix g 1000000000 src l_lowcost l_edge_parent hm PreH10 PreH11 hinit
  have hselected0:selected_edges_match_state g src s_after l_edge_parent0:=by rw[PreH21];exact initSt_selected_edges_match_state g src l_edge_parent0
  have hcostlen:Zlength l_lowcost0=n:=by
    rw[PreH28,Zlength_replace_Znth]
    simp only[repeat_Z,Zlength,List.length_replicate,Int.ofNat_eq_coe];omega
  have hparentlen:Zlength l_edge_parent0=n:=by
    rw[PreH29]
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
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH18,PreH19,PreH20,PreH21,PreH25,PreH28,PreH29,PreH30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : (j = n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH18,PreH19,PreH20,PreH21,PreH25,PreH28,PreH29,PreH30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH18,PreH19,PreH20,PreH21,PreH25,PreH28,PreH29,PreH30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH18,PreH19,PreH20,PreH21,PreH25,PreH28,PreH29,PreH30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : ((0 : Int) <= minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH18,PreH19,PreH20,PreH21,PreH25,PreH28,PreH29,PreH30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : (minIndex < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH18,PreH19,PreH20,PreH21,PreH25,PreH28,PreH29,PreH30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : (src = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH18,PreH19,PreH20,PreH21,PreH25,PreH28,PreH29,PreH30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : (2 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH18,PreH19,PreH20,PreH21,PreH25,PreH28,PreH29,PreH30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp8 : (n < INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH18,PreH19,PreH20,PreH21,PreH25,PreH28,PreH29,PreH30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp9 : (prim_input_weight_bound n 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH18,PreH19,PreH20,PreH21,PreH25,PreH28,PreH29,PreH30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp10 : (PrimEnv g src) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH18,PreH19,PreH20,PreH21,PreH25,PreH28,PreH29,PreH30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp11 : (i = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH18,PreH19,PreH20,PreH21,PreH25,PreH28,PreH29,PreH30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp12 : (minIndex = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH18,PreH19,PreH20,PreH21,PreH25,PreH28,PreH29,PreH30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp13 : ((i = (0 : Int)) -> (min = (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH18,PreH19,PreH20,PreH21,PreH25,PreH28,PreH29,PreH30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp14 : (((1 <= i) ∧ (i < n)) -> (min = ((@Znth Int) (minIndex) ((l_lowcost0)) ((0 : Int))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH18,PreH19,PreH20,PreH21,PreH25,PreH28,PreH29,PreH30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp15 : (INT_MIN <= min) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH18,PreH19,PreH20,PreH21,PreH25,PreH28,PreH29,PreH30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp16 : (min <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH18,PreH19,PreH20,PreH21,PreH25,PreH28,PreH29,PreH30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp17 : (growing_subgraph_state g (s_after)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH18,PreH19,PreH20,PreH21,PreH25,PreH28,PreH29,PreH30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp18 : (visited_matches_state g (s_after) ((@replace_Znth Int) (minIndex) (1) ((l_visited)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH18,PreH19,PreH20,PreH21,PreH25,PreH28,PreH29,PreH30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp19 : ((state_vertex_count ((s_after))) = (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH18,PreH19,PreH20,PreH21,PreH25,PreH28,PreH29,PreH30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp20 : (selected_edges_match_state g src (s_after) (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH18,PreH19,PreH20,PreH21,PreH25,PreH28,PreH29,PreH30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp21 : (scan_matrix_row_full_update n g matrix 1000000000 (s_after) minIndex (l_lowcost0) (l_edge_parent0) l_lowcost (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH18,PreH19,PreH20,PreH21,PreH25,PreH28,PreH29,PreH30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp22 : (lowcost_parent_match g (s_after) l_lowcost (l_edge_parent) 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH18,PreH19,PreH20,PreH21,PreH25,PreH28,PreH29,PreH30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp23 : (lowcost_sum_matches_state (s_after) l_lowcost) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH18,PreH19,PreH20,PreH21,PreH25,PreH28,PreH29,PreH30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp24 : (lowcost_values_in_range 1000000000 l_lowcost) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH18,PreH19,PreH20,PreH21,PreH25,PreH28,PreH29,PreH30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp25 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((s_after))) (Prim2_loop (g) (i)) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH10,PreH18,PreH19,PreH20,PreH21,PreH25,PreH28,PreH29,PreH30] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(l_visited),(l_lowcost0),(l_edge_parent0),(l_edge_parent),(s_after), ?_⟩
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor
  all_goals (try simpa only [PreH10] using PreH32)
  all_goals first
    | (simpa only [PreH10,PreH29] using PreH32)

theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_16_1_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_16_1_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_16_1_boot
  right
  intro matrix g src X n l_visited l_lowcost0 l_lowcost l_vertex_parent l_edge_parent0 l_edge_parent s_after i minIndex min PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26
  intro heap hh
  have hsp:
    TT && emp
    |-- emp := by
    try simp only[PreH5,PreH19]
    exact fun _ h=>h.2
  have hp0 : (growing_subgraph_state g (s_after)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH19] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : (visited_matches_state g (s_after) ((@replace_Znth Int) (minIndex) (1) (l_visited))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH19] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : ((state_vertex_count ((s_after))) = (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH19] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : (selected_edges_match_state g (0 : Int) (s_after) (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH19] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : (lowcost_parent_match g (s_after) l_lowcost (l_edge_parent) 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH19] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : (lowcost_sum_matches_state (s_after) l_lowcost) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH19] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((s_after))) (Prim2_loop (g) (i)) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH19] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(l_edge_parent),(s_after), ?_⟩
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor
  all_goals (try simpa only [PreH5] using PreH21)
  all_goals first
    | (simpa only [PreH5] using PreH21)

theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_16_2_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_16_2_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_16_2_boot
  right
  intro matrix g src X n l_visited l_lowcost0 l_lowcost l_vertex_parent l_edge_parent0 l_edge_parent s_after i minIndex min PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26
  intro heap hh
  have hsp:
    TT && emp
    |-- emp := by
    try simp only[PreH5,PreH11,PreH12,PreH19]
    exact fun _ h=>h.2
  have hp0 : (growing_subgraph_state g (s_after)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH11,PreH12,PreH19] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : (visited_matches_state g (s_after) ((@replace_Znth Int) ((0 : Int)) (1) (l_visited))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH11,PreH12,PreH19] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : ((state_vertex_count ((s_after))) = ((0 : Int) + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH11,PreH12,PreH19] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : (selected_edges_match_state g (0 : Int) (s_after) (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH11,PreH12,PreH19] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : (lowcost_parent_match g (s_after) l_lowcost (l_edge_parent) 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH11,PreH12,PreH19] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : (lowcost_sum_matches_state (s_after) l_lowcost) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH11,PreH12,PreH19] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((s_after))) (Prim2_loop (g) ((0 : Int))) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH5,PreH11,PreH12,PreH19] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(l_edge_parent),(s_after), ?_⟩
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor
  all_goals (try simpa only [PreH5] using PreH21)
  all_goals first
    | (simpa only [PreH5] using PreH21)

theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_17_1_running : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_17_1_running := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_17_1_running
  right
  intro g src X n l_visited l_lowcost l_vertex_parent l_edge_parent s_after i minIndex min l_visited_2 l_lowcost_2 l_vertex_parent_2 l_edge_parent_2 s i_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41
  intro heap hh
  have hmin:=min_vertex_in_range_empty g s 1000000000 l_lowcost_2 l_edge_parent_2
  have hsp:
    TT && emp
    |-- emp := by
    try simp only[PreH26,PreH12,PreH26,PreH36]
    exact fun _ h=>h.2
  have hp0 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH26,PreH12,PreH26,PreH36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH26,PreH12,PreH26,PreH36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : ((0 : Int) <= (state_vertex_count (s))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH26,PreH12,PreH26,PreH36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : (INT_MIN <= 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH26,PreH12,PreH26,PreH36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : (1000000000 <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH26,PreH12,PreH26,PreH36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((s))) (Prim2_loop (g) (((state_vertex_count (s)) - 1))) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH26,PreH12,PreH26,PreH36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : (growing_subgraph_state g (s)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH26,PreH12,PreH26,PreH36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : (visited_matches_state g (s) l_visited_2) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH26,PreH12,PreH26,PreH36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp8 : ((state_vertex_count ((s))) = (state_vertex_count (s))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH26,PreH12,PreH26,PreH36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp9 : (selected_edges_match_state g (0 : Int) (s) (l_edge_parent_2)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH26,PreH12,PreH26,PreH36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp10 : (lowcost_parent_match g (s) l_lowcost_2 (l_edge_parent_2) 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH26,PreH12,PreH26,PreH36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp11 : (lowcost_sum_matches_state (s) l_lowcost_2) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH26,PreH12,PreH26,PreH36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp12 : (((state_vertex_count (s)) < n) -> (candidate_vertex_exists_in_range n g (s) l_lowcost_2 (l_edge_parent_2) 1000000000)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH26,PreH12,PreH26,PreH36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp13 : (min_vertex_in_range g (s) (0 : Int) 1000000000 (-1) l_lowcost_2 (l_edge_parent_2)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH26,PreH12,PreH26,PreH36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp14 : (((-1) = (-1)) -> (1000000000 = 1000000000)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH26,PreH12,PreH26,PreH36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp15 : (((-1) ≠ (-1)) -> (1000000000 = ((@Znth Int) ((-1)) (l_lowcost_2) ((0 : Int))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH26,PreH12,PreH26,PreH36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp16 : (((-1) ≠ (-1)) -> (((0 : Int) <= (-1)) ∧ ((-1) < (0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH26,PreH12,PreH26,PreH36] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(l_edge_parent_2),(s), ?_⟩
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor
  all_goals (try simpa only [PreH4] using PreH38)
  all_goals first
    | (simpa only [PreH4,PreH26] using PreH14)
    | (simpa only [PreH4,PreH26] using PreH38)

theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_8_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_8_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_8_boot
  right
  intro g src X n i i_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18
  have hb := init_lowcost_values_in_range n 1000000000 (by omega) (by omega)
  Exists (initSt g src)
  entailer!

theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_9_2_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_9_2_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_9_2_boot
  left
  intro matrix g src X n graph l_visited l_lowcost l_vertex_parent l_edge_parent s j i min minIndex visited lowcost vertex_parent PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31
  have hm_heap :
    (naive_C_Rules.IntArray.full lowcost n l_lowcost)
  ** (naive_C_Rules.IntArray.full visited n l_visited)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full vertex_parent n l_vertex_parent)
    |-- “ adjacency_matrix_model n matrix g 1000000000 ” := by
    prop_apply (graph_model n g graph matrix)
    entailer!
  have hl_heap :
    (naive_C_Rules.IntArray.full lowcost n l_lowcost)
  ** (naive_C_Rules.IntArray.full visited n l_visited)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full vertex_parent n l_vertex_parent)
    |-- “ Zlength l_lowcost=n ” := by
    prop_apply (naive_C_Rules.IntArray.full_Zlength lowcost n l_lowcost)
    entailer!
  have hsp :
    (naive_C_Rules.IntArray.full lowcost n l_lowcost)
  ** (naive_C_Rules.IntArray.full visited n l_visited)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full vertex_parent n l_vertex_parent)
    |-- (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
  ** (naive_C_Rules.IntArray.full vertex_parent n l_vertex_parent) := by cancel
  intro heap hh
  have hm := hm_heap heap hh
  have hl := hl_heap heap hh
  have hb := PreH26 j (by rw [hl]; omega)
  have hn := min_vertex_in_range_take_current_from_arrays n matrix g s j 1000000000 min minIndex l_lowcost l_edge_parent l_visited hm PreH20 PreH24 PreH28 (by omega) PreH2 PreH1 PreH29 PreH30
  have hp0 : 0≤j+1 := by omega
  have hp1 : INT_MIN≤Znth j l_lowcost 0 := by simp only [INT_MIN]; omega
  have hp2 : Znth j l_lowcost 0≤INT_MAX := by simp only [INT_MAX]; omega
  have hp3 : j = -1 → Znth j l_lowcost 0 = 1000000000 := by omega
  have hp4 : j ≠ -1 → Znth j l_lowcost 0 = Znth j l_lowcost 0 := fun _=>rfl
  have hp5 : j ≠ -1 → 0≤j ∧ j<j+1 := by intro _; constructor <;> omega
  refine ⟨l_visited,l_lowcost,l_vertex_parent,l_edge_parent,s,?_⟩
  have hs := hsp heap hh
  repeat' first | assumption | constructor | omega


theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_9_4_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_9_4_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_9_4_boot
  right
  intro g src X n l_visited l_lowcost l_vertex_parent l_edge_parent s j i min minIndex PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24
  have hj : 0≤j ∧ j<n := by omega
  have hv : l_visited=repeat_Z 0 n := by assumption
  have hz : Znth j l_visited 0=0 := by
    rw [hv]
    unfold repeat_Z
    exact Znth_repeat_lt 0 n.toNat j 0 (by simpa only [Int.ofNat_eq_coe, Int.toNat_of_nonneg (by omega : 0≤n)] using hj)
  exfalso
  omega

theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_9_5_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_9_5_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_9_5_boot
  right
  intro g src X n l_visited l_lowcost l_vertex_parent l_edge_parent s j i min minIndex PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25
  intro heap hh
  have hinitlen:Zlength (repeat_Z (1000000000:Int) n)=n:=by simp only[repeat_Z,Zlength,List.length_replicate,Int.ofNat_eq_coe];omega
  have hllen:Zlength l_lowcost=n:=by rw[PreH21,Zlength_replace_Znth,hinitlen]
  have hb:=PreH22 j (by rw[hllen];omega)
  have hzero:Znth 0 l_lowcost 0=0:=by rw[PreH21,Znth_replace_Znth_Same 0 _ 0 0 (by rw[hinitlen];omega)]
  have hj:1≤j:=by
    by_contra hn
    have hj0:j=0:=by omega
    have hx:=PreH18 hj0
    have hineq:=PreH1
    rw[hj0,hzero] at hineq
    omega
  have hm0:=PreH19 hj
  have hsp:
    TT && emp
    |-- emp := by
    try simp only[PreH8,PreH16,PreH21,PreH23,PreH25]
    exact fun _ h=>h.2
  have hp0 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH16,PreH21,PreH23,PreH25] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : ((j + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH16,PreH21,PreH23,PreH25] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : (((j + 1) = (0 : Int)) -> ((min = 1000000000) ∧ (minIndex = (-1)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH16,PreH21,PreH23,PreH25] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : ((1 <= (j + 1)) -> ((min = (0 : Int)) ∧ (minIndex = (0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH16,PreH21,PreH23,PreH25] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < (j + 1)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH16,PreH21,PreH23,PreH25] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : (lowcost_values_in_range 1000000000 ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH8,PreH16,PreH21,PreH23,PreH25] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(s), ?_⟩
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor


theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_10_2_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_10_2_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_10_2_boot
  left
  intro matrix g src X n graph l_visited l_lowcost l_vertex_parent l_edge_parent s j i min minIndex visited lowcost vertex_parent PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have hm_heap:
    ((( &( "j" ) )) # Int |-> (j))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
  ** (naive_C_Rules.IntArray.full vertex_parent n l_vertex_parent)
    |-- “ adjacency_matrix_model n matrix g 1000000000 ” := by
    unfold GraphMatrixPtr.store_graph
    entailer!
  have hlen_heap:
    ((( &( "j" ) )) # Int |-> (j))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
  ** (naive_C_Rules.IntArray.full vertex_parent n l_vertex_parent)
    |-- “ Zlength l_lowcost=n ” := by
    prop_apply (naive_C_Rules.IntArray.full_Zlength lowcost n l_lowcost)
    entailer!
  intro heap hh
  have hm:=hm_heap heap hh
  have hlen:=hlen_heap heap hh
  have hj:j=n:=by omega
  have hcan:=PreH25 (by omega)
  have hmin:min_vertex_in_range g s n 1000000000 minIndex l_lowcost l_edge_parent:=hj ▸ PreH26
  have hne:=min_vertex_in_range_not_minus_one n g s 1000000000 minIndex l_lowcost l_edge_parent hcan hmin
  have hselected:=min_vertex_parent_is_min_cut_edge n matrix g s l_lowcost l_edge_parent 1000000000 minIndex hm PreH22 hmin hne
  obtain ⟨chosen_u,hpair⟩:=min_vertex_parent_pair_exists n g s l_lowcost l_edge_parent 1000000000 minIndex hmin hne
  have hval:=PreH28 hne
  have hib:=PreH29 hne
  have hsp:
    ((( &( "j" ) )) # Int |-> (j))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
  ** (naive_C_Rules.IntArray.full vertex_parent n l_vertex_parent)
    |-- ((( &( "j" ) )) # Int |-> (n))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n (l_visited))
  ** (naive_C_Rules.IntArray.full lowcost n (l_lowcost))
  ** (naive_C_Rules.IntArray.full vertex_parent n l_vertex_parent) := by
    try simp only[PreH6,PreH19,hj]
    cancel
  have hp0 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH6,PreH19,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH6,PreH19,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : ((0 : Int) <= minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH6,PreH19,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : (minIndex < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH6,PreH19,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : (src = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH6,PreH19,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : (2 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH6,PreH19,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : (n < INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH6,PreH19,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : (prim_input_weight_bound n 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH6,PreH19,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp8 : (PrimEnv g src) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH6,PreH19,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp9 : (INT_MIN <= min) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH6,PreH19,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp10 : (min <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH6,PreH19,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp11 : (1 <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH6,PreH19,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp12 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH6,PreH19,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp13 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((s))) (Prim2_loop (g) ((i - 1))) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH6,PreH19,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp14 : (growing_subgraph_state g (s)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH6,PreH19,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp15 : (visited_matches_state g (s) (l_visited)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH6,PreH19,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp16 : ((state_vertex_count ((s))) = i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH6,PreH19,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp17 : (selected_edges_match_state g src (s) (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH6,PreH19,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp18 : (lowcost_parent_match g (s) (l_lowcost) (l_edge_parent) 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH6,PreH19,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp19 : (lowcost_sum_matches_state (s) (l_lowcost)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH6,PreH19,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp20 : (lowcost_values_in_range 1000000000 (l_lowcost)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH6,PreH19,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp21 : (candidate_vertex_exists_in_range n g (s) (l_lowcost) (l_edge_parent) 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH6,PreH19,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp22 : (minIndex ≠ (-1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH6,PreH19,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp23 : (min = ((@Znth Int) (minIndex) ((l_lowcost)) ((0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH6,PreH19,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp24 : (selected_parent_edge_is_min_cut_edge g (s) (l_edge_parent) minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH6,PreH19,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp25 : (selected_parent_pair g (s) (l_edge_parent) minIndex (chosen_u) (minIndex)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH6,PreH19,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp26 : (min_vertex_in_range g (s) n 1000000000 minIndex (l_lowcost) (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH6,PreH19,hj] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(l_visited),(l_lowcost),(l_vertex_parent),(l_edge_parent),(s),(chosen_u),(minIndex), ?_⟩
  have hsp_result := hsp heap hh
  repeat' first | assumption | constructor


theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_11_2_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_11_2_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_11_2_boot
  left
  intro matrix g src X n graph l_visited l_lowcost l_vertex_parent l_edge_parent s u v i minIndex min visited lowcost vertex_parent PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have hm_heap:
    (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
  ** (naive_C_Rules.IntArray.full vertex_parent n l_vertex_parent)
    |-- “ adjacency_matrix_model n matrix g 1000000000 ” := by
    unfold GraphMatrixPtr.store_graph
    entailer!
  have hlen_heap:
    (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
  ** (naive_C_Rules.IntArray.full vertex_parent n l_vertex_parent)
    |-- “ Zlength l_lowcost=n ” := by
    prop_apply (naive_C_Rules.IntArray.full_Zlength lowcost n l_lowcost)
    entailer!
  have hvl_heap:
    (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
  ** (naive_C_Rules.IntArray.full vertex_parent n l_vertex_parent)
    |-- “ Zlength (replace_Znth minIndex 1 l_visited)=n ” := by
    prop_apply (naive_C_Rules.IntArray.full_Zlength visited n (replace_Znth minIndex 1 l_visited))
    entailer!
  intro heap hh
  have hm:=hm_heap heap hh
  have hlen:=hlen_heap heap hh
  have hvl:=hvl_heap heap hh
  obtain ⟨next,hadd⟩:=selected_parent_add_to_mst_exists g src s l_edge_parent minIndex u v PreH12 PreH18 PreH30
  have hrow:=hm.1.2 minIndex (by omega)
  have hgrow:=selected_parent_add_to_mst_growing g s next l_edge_parent minIndex PreH18 hadd
  have hcount:=selected_parent_add_to_mst_state_vertex_count g s next l_edge_parent minIndex PreH18 hadd
  have hcounti:state_vertex_count next=i+1:=by omega
  have hsafe:=selected_parent_prim2_loop_step n matrix g 1000000000 i X s next l_edge_parent minIndex PreH12.1 hm PreH15 PreH4 PreH17 PreH29 hadd
  have hvis:=selected_parent_add_to_mst_visited_matches_replaced_len n matrix g 1000000000 s next l_edge_parent minIndex l_visited hm hvl hadd PreH19
  have hparent:=selected_parent_add_to_mst_parent_edges_match g src s next l_edge_parent minIndex PreH18 PreH21 hadd
  have hsum:=selected_parent_add_to_mst_lowcost_sum_matches_state g s next l_lowcost l_edge_parent 1000000000 minIndex (PreH7 ▸ PreH12) PreH18 PreH23 PreH24 hadd
  have hsplit:
    (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
  ** (naive_C_Rules.IntArray.full vertex_parent n l_vertex_parent)
    |-- EX row_ptr : Int, (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex (row_ptr) matrix)
  ** (((graph + (minIndex * sizeof(PTR)))) # Ptr |-> ((row_ptr)))
  ** (naive_C_Rules.IntArray.full (row_ptr) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) ((l_visited))))
  ** (naive_C_Rules.IntArray.full lowcost n (l_lowcost))
  ** (naive_C_Rules.IntArray.full vertex_parent n l_vertex_parent) := by
    unfold GraphMatrixPtr.store_graph
    Intros
    sep_apply (naive_C_Rules.IntPtrArray2.full_split_to_missing_i graph minIndex n matrix (by omega))
    Intros row_ptr
    Exists row_ptr
    entailer!
  obtain ⟨row_ptr,hspval⟩:=hsplit heap hh
  have hp0 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH7,PreH20,PreH28] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH7,PreH20,PreH28] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : ((0 : Int) <= minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH7,PreH20,PreH28] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : (minIndex < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH7,PreH20,PreH28] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH7,PreH20,PreH28] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH7,PreH20,PreH28] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : (src = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH7,PreH20,PreH28] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : (2 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH7,PreH20,PreH28] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp8 : (n < INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH7,PreH20,PreH28] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp9 : (prim_input_weight_bound n 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH7,PreH20,PreH28] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp10 : (PrimEnv g src) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH7,PreH20,PreH28] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp11 : (INT_MIN <= min) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH7,PreH20,PreH28] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp12 : (min <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH7,PreH20,PreH28] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp13 : (1 <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH7,PreH20,PreH28] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp14 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH7,PreH20,PreH28] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp15 : (min = ((@Znth Int) (minIndex) ((l_lowcost)) ((0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH7,PreH20,PreH28] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp16 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((next))) (Prim2_loop (g) (i)) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH7,PreH20,PreH28] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp17 : (growing_subgraph_state g (s)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH7,PreH20,PreH28] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp18 : (visited_matches_state g (s) (l_visited)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH7,PreH20,PreH28] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp19 : ((state_vertex_count ((s))) = i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH7,PreH20,PreH28] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp20 : (selected_edges_match_state g src (s) (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH7,PreH20,PreH28] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp21 : (lowcost_parent_match g (s) (l_lowcost) (l_edge_parent) 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH7,PreH20,PreH28] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp22 : (lowcost_sum_matches_state (s) (l_lowcost)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH7,PreH20,PreH28] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp23 : (lowcost_values_in_range 1000000000 (l_lowcost)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH7,PreH20,PreH28] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp24 : (selected_parent_edge_is_min_cut_edge g (s) (l_edge_parent) minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH7,PreH20,PreH28] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp25 : (selected_parent_pair g (s) (l_edge_parent) minIndex (u) (v)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH7,PreH20,PreH28] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp26 : (selected_parent_add_to_mst g (s) (next) (l_edge_parent) minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH7,PreH20,PreH28] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp27 : (growing_subgraph_state g (next)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH7,PreH20,PreH28] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp28 : (visited_matches_state g (next) ((@replace_Znth Int) (minIndex) (1) ((l_visited)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH7,PreH20,PreH28] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp29 : ((state_vertex_count ((next))) = (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH7,PreH20,PreH28] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp30 : (selected_edges_match_state g src (next) (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH7,PreH20,PreH28] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp31 : (lowcost_sum_matches_state (next) (l_lowcost)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH7,PreH20,PreH28] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp32 : (lowcost_values_in_range 1000000000 (l_lowcost)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH7,PreH20,PreH28] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(l_visited),(l_lowcost),(l_vertex_parent),(l_edge_parent),(s),(next),(u),(v),(row_ptr), ?_⟩
  have hsp_result := hspval
  repeat' first | assumption | constructor


theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_14_1_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_14_1_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_14_1_boot
  right
  intro matrix g src X n graph l_visited l_lowcost0 l_lowcost l_vertex_parent l_edge_parent0 l_edge_parent s s_after w minIndex j i min selected_row visited lowcost vertex_parent PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42
  have hcl_heap :
    (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (naive_C_Rules.IntArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (w))
  ** (naive_C_Rules.IntArray.missing_i vertex_parent j (0 : Int) n l_vertex_parent)
  ** (((vertex_parent + (j * sizeof(INT)))) # Int |-> (minIndex))
    |-- “ Zlength l_lowcost=n ” := by
    prop_apply (naive_C_Rules.IntArray.missing_i_Zlength lowcost j 0 n l_lowcost)
    entailer!
  intro heap hh
  have hm:adjacency_matrix_model n matrix g 1000000000:=PreH19
  have hrow:=hm.1.2 minIndex (by omega)
  have hvj:=adjacency_matrix_vertex_in_graph n matrix g 1000000000 j hm (by omega)
  have hrow0:Zlength (Znth 0 matrix [])=n:=by simpa only[PreH27] using hrow
  have hcl:=hcl_heap heap hh
  have hjc:0≤j ∧ j<Zlength l_lowcost:=by rw[hcl];omega
  have hout:¬vvalid s_after.graph_in_state j:=by
    intro hv
    exact ((PreH32 j hvj).mpr hv) PreH10
  have hne:matrix_entry matrix minIndex j≠1000000000:=by simpa only[matrix_entry,←PreH11] using PreH12
  have hsrc : j ≠ src := by
    intro h
    apply hout
    rw [PreH29]
    exact (initSt_vvalid g src j).mpr h
  have hneq : minIndex ≠ j := by
    intro h
    exact hsrc (by omega)
  have hvp := vertex_parent_matches_edge_parent_update_matrix n matrix g 1000000000 src l_vertex_parent l_edge_parent minIndex j hm PreH40 (by omega) (by omega) hneq hsrc hne
  have hlt:matrix_entry matrix minIndex j<Znth j l_lowcost 0:=by simpa only[matrix_entry,←PreH11] using PreH9
  have hv:0≤matrix_entry matrix minIndex j ∧ matrix_entry matrix minIndex j≤1000000000:=by
    rcases hm.2.2.1 minIndex j (by omega) (by omega) with he|hb
    · exact False.elim (hne he)
    · exact ⟨hb.1,le_of_lt hb.2⟩
  have hstep:=scan_one_matrix_neighbor_update_take n g matrix 1000000000 s_after minIndex j l_lowcost l_edge_parent hm (by omega) (by omega) hout hne hlt
  have hsum:=lowcost_sum_matches_state_replace_outside g s_after l_lowcost j (matrix_entry matrix minIndex j) 1000000000 PreH31 hout hjc hv (by rw[hcl];exact PreH24) (fun v hv=>by rw[hcl];exact adjacency_matrix_vertex_bounds n matrix g 1000000000 v hm hv) PreH42 PreH41
  have hvalues:=lowcost_values_replace l_lowcost 1000000000 j (matrix_entry matrix minIndex j) hjc hv PreH42
  have hscan:=scan_matrix_row_prefix_update_snoc g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent (replace_Znth j (matrix_entry matrix minIndex j) l_lowcost) (replace_Znth j (undirected_edge minIndex j) l_edge_parent) (by omega) PreH39 hstep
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
    simp only[replace_Znth_Znth,PreH11,matrix_entry]
    try simp only[PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0]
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
  have hsp_full :
    (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (naive_C_Rules.IntArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (w))
  ** (naive_C_Rules.IntArray.missing_i vertex_parent j (0 : Int) n l_vertex_parent)
  ** (((vertex_parent + (j * sizeof(INT)))) # Int |-> (minIndex))
    |-- (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (naive_C_Rules.IntArray.full selected_row ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n)))))
  ** (naive_C_Rules.IntArray.full lowcost n (replace_Znth j (matrix_entry matrix minIndex j) l_lowcost))
  ** (naive_C_Rules.IntArray.full vertex_parent n (replace_Znth j minIndex l_vertex_parent)) := by
    sep_apply (merge_int vertex_parent j n minIndex l_vertex_parent (by omega))
    sep_apply hsp
    cancel
  have hp0 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : ((j + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : ((0 : Int) <= minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : (minIndex < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp8 : (src = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp9 : (2 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp10 : (n < INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp11 : (prim_input_weight_bound n 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp12 : (PrimEnv g src) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp13 : (INT_MIN <= min) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp14 : (min <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp15 : (i = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp16 : (minIndex = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp17 : (min = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((initSt (g) (src)))) (Prim2_loop (g) ((0 : Int))) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp19 : (growing_subgraph_state g (initSt (g) (src))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp20 : (visited_matches_state g (initSt (g) (src)) ((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp21 : ((state_vertex_count ((initSt (g) (src)))) = 1) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp22 : (lowcost_sum_matches_state (initSt (g) (src)) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp23 : (lowcost_values_in_range 1000000000 ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp24 : (scan_matrix_row_prefix_update g matrix 1000000000 (initSt (g) (src)) minIndex (j + 1) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) (default_edge_list (n)) (replace_Znth j (matrix_entry matrix minIndex j) l_lowcost) (replace_Znth j (undirected_edge minIndex j) l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp25 : (lowcost_sum_matches_state (initSt (g) (src)) (replace_Znth j (matrix_entry matrix minIndex j) l_lowcost)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp26 : (lowcost_values_in_range 1000000000 (replace_Znth j (matrix_entry matrix minIndex j) l_lowcost)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp27 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp28 : ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH26,PreH27,PreH28,PreH29,PreH33,PreH36,PreH37,PreH38,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(replace_Znth j (matrix_entry matrix minIndex j) l_lowcost),(replace_Znth j minIndex l_vertex_parent),(replace_Znth j (undirected_edge minIndex j) l_edge_parent),(s), ?_⟩
  have hsp_result := hsp_full heap hh
  repeat' first | assumption | constructor


theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_14_2_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_14_2_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_14_2_boot
  right
  intro matrix g src X n graph l_visited l_lowcost0 l_lowcost l_vertex_parent l_edge_parent0 l_edge_parent s s_after u v w minIndex j i min selected_row visited lowcost vertex_parent PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47
  have hcl_heap :
    (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (naive_C_Rules.IntArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (w))
  ** (naive_C_Rules.IntArray.missing_i vertex_parent j (0 : Int) n l_vertex_parent)
  ** (((vertex_parent + (j * sizeof(INT)))) # Int |-> (minIndex))
    |-- “ Zlength l_lowcost=n ” := by
    prop_apply (naive_C_Rules.IntArray.missing_i_Zlength lowcost j 0 n l_lowcost)
    entailer!
  intro heap hh
  have hm:adjacency_matrix_model n matrix g 1000000000:=PreH19
  have hrow:=hm.1.2 minIndex (by omega)
  have hvj:=adjacency_matrix_vertex_in_graph n matrix g 1000000000 j hm (by omega)
  have hvmin:=adjacency_matrix_vertex_in_graph n matrix g 1000000000 minIndex hm (by omega)
  have hminlen:=PreH34.1 minIndex hvmin
  have hminval:=PreH43 minIndex hminlen.1
  have hcl:=hcl_heap heap hh
  have hjc:0≤j ∧ j<Zlength l_lowcost:=by rw[hcl];omega
  have hout:¬vvalid s_after.graph_in_state j:=by
    intro hv
    exact ((PreH39 j hvj).mpr hv) PreH10
  have hne:matrix_entry matrix minIndex j≠1000000000:=by simpa only[matrix_entry,←PreH11] using PreH12
  have hsrc : j ≠ src := by
    intro h
    apply hout
    rw [h]
    exact PreH41.1
  have hneq : minIndex ≠ j := by
    intro h
    apply hout
    exact (selected_parent_add_to_mst_vvalid g s s_after l_edge_parent0 minIndex j PreH37).mpr (Or.inr h.symm)
  have hvp := vertex_parent_matches_edge_parent_update_matrix n matrix g 1000000000 src l_vertex_parent l_edge_parent minIndex j hm PreH45 (by omega) (by omega) hneq hsrc hne
  have hlt:matrix_entry matrix minIndex j<Znth j l_lowcost 0:=by simpa only[matrix_entry,←PreH11] using PreH9
  have hv:0≤matrix_entry matrix minIndex j ∧ matrix_entry matrix minIndex j≤1000000000:=by
    rcases hm.2.2.1 minIndex j (by omega) (by omega) with he|hb
    · exact False.elim (hne he)
    · exact ⟨hb.1,le_of_lt hb.2⟩
  have hstep:=scan_one_matrix_neighbor_update_take n g matrix 1000000000 s_after minIndex j l_lowcost l_edge_parent hm (by omega) (by omega) hout hne hlt
  have hsum:=lowcost_sum_matches_state_replace_outside g s_after l_lowcost j (matrix_entry matrix minIndex j) 1000000000 PreH38 hout hjc hv (by rw[hcl];exact PreH24) (fun v hv=>by rw[hcl];exact adjacency_matrix_vertex_bounds n matrix g 1000000000 v hm hv) PreH47 PreH46
  have hvalues:=lowcost_values_replace l_lowcost 1000000000 j (matrix_entry matrix minIndex j) hjc hv PreH47
  have hscan:=scan_matrix_row_prefix_update_snoc g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent (replace_Znth j (matrix_entry matrix minIndex j) l_lowcost) (replace_Znth j (undirected_edge minIndex j) l_edge_parent) (by omega) PreH44 hstep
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
    simp only[replace_Znth_Znth,PreH11,matrix_entry]
    try simp only[PreH11,PreH20,PreH28,PreH32,PreH40]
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
  have hsp_full :
    (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (naive_C_Rules.IntArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (w))
  ** (naive_C_Rules.IntArray.missing_i vertex_parent j (0 : Int) n l_vertex_parent)
  ** (((vertex_parent + (j * sizeof(INT)))) # Int |-> (minIndex))
    |-- (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (naive_C_Rules.IntArray.full selected_row ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (naive_C_Rules.IntArray.full lowcost n (replace_Znth j (matrix_entry matrix minIndex j) l_lowcost))
  ** (naive_C_Rules.IntArray.full vertex_parent n (replace_Znth j minIndex l_vertex_parent)) := by
    sep_apply (merge_int vertex_parent j n minIndex l_vertex_parent (by omega))
    sep_apply hsp
    cancel
  have hp0 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : ((j + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : ((0 : Int) <= minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : (minIndex < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp8 : (src = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp9 : (2 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp10 : (n < INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp11 : (prim_input_weight_bound n 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp12 : (PrimEnv g src) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp13 : (INT_MIN <= min) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp14 : (min <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp15 : (1 <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp16 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp17 : (min = ((@Znth Int) (minIndex) ((l_lowcost0)) ((0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((s_after))) (Prim2_loop (g) (i)) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp19 : (growing_subgraph_state g (s)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp20 : (visited_matches_state g (s) (l_visited)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp21 : ((state_vertex_count ((s))) = i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp22 : (selected_edges_match_state g src (s) (l_edge_parent0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp23 : (lowcost_parent_match g (s) (l_lowcost0) (l_edge_parent0) 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp24 : (selected_parent_edge_is_min_cut_edge g (s) (l_edge_parent0) minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp25 : (selected_parent_pair g (s) (l_edge_parent0) minIndex (u) (v)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp26 : (selected_parent_add_to_mst g (s) (s_after) (l_edge_parent0) minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp27 : (growing_subgraph_state g (s_after)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp28 : (visited_matches_state g (s_after) ((@replace_Znth Int) (minIndex) (1) ((l_visited)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp29 : ((state_vertex_count ((s_after))) = (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp30 : (selected_edges_match_state g src (s_after) (l_edge_parent0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp31 : (lowcost_sum_matches_state (s_after) (l_lowcost0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp32 : (lowcost_values_in_range 1000000000 (l_lowcost0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp33 : (scan_matrix_row_prefix_update g matrix 1000000000 (s_after) minIndex (j + 1) (l_lowcost0) (l_edge_parent0) (replace_Znth j (matrix_entry matrix minIndex j) l_lowcost) (replace_Znth j (undirected_edge minIndex j) l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp34 : (lowcost_sum_matches_state (s_after) (replace_Znth j (matrix_entry matrix minIndex j) l_lowcost)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp35 : (lowcost_values_in_range 1000000000 (replace_Znth j (matrix_entry matrix minIndex j) l_lowcost)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp36 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp37 : ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH11,PreH20,PreH28,PreH32,PreH40] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(l_visited),(l_lowcost0),(replace_Znth j (matrix_entry matrix minIndex j) l_lowcost),(replace_Znth j minIndex l_vertex_parent),(l_edge_parent0),(replace_Znth j (undirected_edge minIndex j) l_edge_parent),(s),(s_after),(u),(v), ?_⟩
  have hsp_result := hsp_full heap hh
  repeat' first | assumption | constructor


theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_14_6_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_14_6_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_14_6_boot
  right
  intro matrix g src X n graph l_visited l_lowcost0 l_lowcost l_vertex_parent l_edge_parent0 l_edge_parent s s_after w minIndex j i min selected_row visited lowcost vertex_parent PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41
  intro heap hh
  have hm:adjacency_matrix_model n matrix g 1000000000:=PreH18
  have hrow:=hm.1.2 minIndex (by omega)
  have hvj:=adjacency_matrix_vertex_in_graph n matrix g 1000000000 j hm (by omega)
  have hrow0:Zlength (Znth 0 matrix [])=n:=by simpa only[PreH26] using hrow
  have hstep:=scan_one_matrix_neighbor_update_skip g matrix 1000000000 s_after minIndex j l_lowcost l_edge_parent (Or.inl ((PreH31 j hvj).mp PreH9))
  have hscan:=scan_matrix_row_prefix_update_snoc g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent (l_lowcost) (l_edge_parent) (by omega) PreH38 hstep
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
    try simp only[PreH10,PreH19,PreH25,PreH26,PreH27,PreH28,PreH32,PreH35,PreH36,PreH37,hrow0]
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
  have hsp_full :
    (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (naive_C_Rules.IntArray.missing_i selected_row j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (((selected_row + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i visited j (0 : Int) n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (((visited + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (((@replace_Znth Int) (minIndex) (1) (l_visited))) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i lowcost j (0 : Int) n l_lowcost)
  ** (((lowcost + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_lowcost) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i vertex_parent j (0 : Int) n l_vertex_parent)
  ** (((vertex_parent + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) (l_vertex_parent) ((-1)))))
    |-- (naive_C_Rules.IntPtrArray2.missing_i graph n minIndex selected_row matrix)
  ** (naive_C_Rules.IntArray.full selected_row ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) ((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n)))))
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
  ** (naive_C_Rules.IntArray.full vertex_parent n l_vertex_parent) := by
    sep_apply (merge_int vertex_parent j n (Znth j l_vertex_parent (-1)) l_vertex_parent (by omega))
    rw [replace_Znth_Znth]
    sep_apply hsp
    cancel
  have hp0 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH25,PreH26,PreH27,PreH28,PreH32,PreH35,PreH36,PreH37,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp1 : ((j + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH25,PreH26,PreH27,PreH28,PreH32,PreH35,PreH36,PreH37,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp2 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH25,PreH26,PreH27,PreH28,PreH32,PreH35,PreH36,PreH37,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp3 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH25,PreH26,PreH27,PreH28,PreH32,PreH35,PreH36,PreH37,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp4 : ((0 : Int) <= minIndex) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH25,PreH26,PreH27,PreH28,PreH32,PreH35,PreH36,PreH37,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp5 : (minIndex < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH25,PreH26,PreH27,PreH28,PreH32,PreH35,PreH36,PreH37,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp6 : (((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int))))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH25,PreH26,PreH27,PreH28,PreH32,PreH35,PreH36,PreH37,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp7 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH25,PreH26,PreH27,PreH28,PreH32,PreH35,PreH36,PreH37,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp8 : (src = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH25,PreH26,PreH27,PreH28,PreH32,PreH35,PreH36,PreH37,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp9 : (2 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH25,PreH26,PreH27,PreH28,PreH32,PreH35,PreH36,PreH37,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp10 : (n < INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH25,PreH26,PreH27,PreH28,PreH32,PreH35,PreH36,PreH37,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp11 : (prim_input_weight_bound n 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH25,PreH26,PreH27,PreH28,PreH32,PreH35,PreH36,PreH37,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp12 : (PrimEnv g src) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH25,PreH26,PreH27,PreH28,PreH32,PreH35,PreH36,PreH37,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp13 : (INT_MIN <= min) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH25,PreH26,PreH27,PreH28,PreH32,PreH35,PreH36,PreH37,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp14 : (min <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH25,PreH26,PreH27,PreH28,PreH32,PreH35,PreH36,PreH37,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp15 : (i = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH25,PreH26,PreH27,PreH28,PreH32,PreH35,PreH36,PreH37,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp16 : (minIndex = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH25,PreH26,PreH27,PreH28,PreH32,PreH35,PreH36,PreH37,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp17 : (min = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH25,PreH26,PreH27,PreH28,PreH32,PreH35,PreH36,PreH37,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp18 : ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is ((initSt (g) (src)))) (Prim2_loop (g) ((0 : Int))) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH25,PreH26,PreH27,PreH28,PreH32,PreH35,PreH36,PreH37,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp19 : (growing_subgraph_state g (initSt (g) (src))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH25,PreH26,PreH27,PreH28,PreH32,PreH35,PreH36,PreH37,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp20 : (visited_matches_state g (initSt (g) (src)) ((@replace_Znth Int) (minIndex) (1) (((@repeat_Z Int) ((0 : Int)) (n))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH25,PreH26,PreH27,PreH28,PreH32,PreH35,PreH36,PreH37,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp21 : ((state_vertex_count ((initSt (g) (src)))) = 1) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH25,PreH26,PreH27,PreH28,PreH32,PreH35,PreH36,PreH37,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp22 : (lowcost_sum_matches_state (initSt (g) (src)) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH25,PreH26,PreH27,PreH28,PreH32,PreH35,PreH36,PreH37,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp23 : (lowcost_values_in_range 1000000000 ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH25,PreH26,PreH27,PreH28,PreH32,PreH35,PreH36,PreH37,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp24 : (scan_matrix_row_prefix_update g matrix 1000000000 (initSt (g) (src)) minIndex (j + 1) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) (default_edge_list (n)) (l_lowcost) (l_edge_parent)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH25,PreH26,PreH27,PreH28,PreH32,PreH35,PreH36,PreH37,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp25 : (lowcost_sum_matches_state (initSt (g) (src)) (l_lowcost)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH25,PreH26,PreH27,PreH28,PreH32,PreH35,PreH36,PreH37,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp26 : (lowcost_values_in_range 1000000000 (l_lowcost)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH25,PreH26,PreH27,PreH28,PreH32,PreH35,PreH36,PreH37,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp27 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH25,PreH26,PreH27,PreH28,PreH32,PreH35,PreH36,PreH37,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  have hp28 : ((j + 1) <= ((@Zlength Int) (((@Znth (List Int)) (minIndex) (matrix) ((@List.nil Int)))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_zero,Int.add_zero,PreH10,PreH19,PreH25,PreH26,PreH27,PreH28,PreH32,PreH35,PreH36,PreH37,hrow0] at * <;> first | assumption | rfl | omega | (intros;constructor <;> omega))
  refine ⟨(l_lowcost),(l_vertex_parent),(l_edge_parent),(s), ?_⟩
  have hsp_result := hsp_full heap hh
  repeat' first | assumption | constructor


theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_17_2_running : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_17_2_running := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_17_2_running
  right
  intro g src X n l_visited l_lowcost l_vertex_parent l_edge_parent s_after i minIndex min l_visited_2 l_lowcost_2 l_vertex_parent_2 l_edge_parent_2 s i_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41
  have hm : min_vertex_in_range g s 0 1000000000 (-1) l_lowcost_2 l_edge_parent_2 := by
    exact min_vertex_in_range_empty g s 1000000000 l_lowcost_2 l_edge_parent_2
  Exists l_edge_parent_2 s
  have hs : safeExec (prim_state_is s) (Prim2_loop g (state_vertex_count s-1)) X := by simpa only [PreH12] using PreH19
  have hp : vertex_parent_matches_edge_parent g 0 l_vertex_parent_2 l_edge_parent_2 := by simpa only [PreH4] using PreH14
  have he : selected_edges_match_state g 0 s l_edge_parent_2 := by simpa only [PreH4] using PreH13
  entailer!
  all_goals first
    | (simpa only [PreH4,PreH26] using PreH14)
    | (simpa only [PreH4,PreH26] using PreH38)

theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_18_1_running : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_18_1_running := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_18_1_running
  left
  intro matrix g src X n graph l_visited l_lowcost l_vertex_parent l_edge_parent s_after i minIndex min visited lowcost vertex_parent PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23
  prop_apply (graph_model n g graph matrix)
  pureIntros
  have hm : adjacency_matrix_model n matrix g 1000000000 := by assumption
  have hc : i+1<n → candidate_vertex_exists_in_range n g s_after l_lowcost l_edge_parent 1000000000 := by
    intro h
    exact unfinished_connected_state_has_candidate_vertex_by_count n matrix g s_after l_lowcost l_edge_parent 1000000000 hm PreH12.prim_connected PreH15 ⟨src,PreH18.1⟩ (by omega) PreH20
  Exists l_visited l_lowcost l_vertex_parent l_edge_parent s_after
  simp only [Int.add_sub_cancel]
  entailer!

theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_18_2_running : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_18_2_running := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_18_2_running
  left
  intro matrix g src X n graph l_visited l_lowcost l_vertex_parent l_edge_parent s_after i minIndex min visited lowcost vertex_parent PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23
  prop_apply (graph_model n g graph matrix)
  pureIntros
  have hm : adjacency_matrix_model n matrix g 1000000000 := by assumption
  have hc : i+1<n → candidate_vertex_exists_in_range n g s_after l_lowcost l_edge_parent 1000000000 := by
    intro h
    exact unfinished_connected_state_has_candidate_vertex_by_count n matrix g s_after l_lowcost l_edge_parent 1000000000 hm PreH12.prim_connected PreH15 ⟨src,PreH18.1⟩ (by omega) PreH20
  Exists l_visited l_lowcost l_vertex_parent l_edge_parent s_after
  simp only [Int.add_sub_cancel]
  entailer!

theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_19_1_running : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_19_1_running := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_19_1_running
  left
  intro matrix g src X n graph l_visited l_lowcost l_vertex_parent l_edge_parent s_after i minIndex min l_visited_2 l_lowcost_2 l_vertex_parent_2 l_edge_parent_2 s i_2 visited lowcost vertex_parent retval PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.PtrArray.undef_full retval n)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited_2)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
  ** (naive_C_Rules.IntArray.full vertex_parent n l_vertex_parent_2)
|--
  EX result_matrix : (List (List Int)), EX l_visited_3 : (List Int), EX l_lowcost_3 : (List Int), EX l_vertex_parent_3 : (List Int), EX l_edge_parent_3 : (List E), EX s_after_2 : St, EX rg : G,
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ ((state_vertex_count (s_after_2)) = n) ” &&
  “ (prim_state_graph_matches rg s_after_2) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent_3) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_3 l_edge_parent_3) ” &&
  “ (result_matrix = (inf_matrix ((0 : Int)) (n) (1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (naive_C_Rules.PtrArray.undef_seg retval (0 : Int) n)
  ** (naive_C_Rules.IntPtrArray2.full retval (0 : Int) result_matrix)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited_3)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_3)
  ** (naive_C_Rules.IntArray.full vertex_parent n l_vertex_parent_3)
  prop_apply (graph_model n g graph matrix)
  pureIntros
  have hm : adjacency_matrix_model n matrix g 1000000000 := by assumption
  have hs := Prim2_loop_finish n matrix g 1000000000 i_2 X s PreH10.prim_graph_valid hm PreH2 PreH4 PreH20
  have hs' : safeExec (prim_state_graph_matches s.graph_in_state) (MonadLib.StateRelMonad.ret ()) X :=
    safeExec_conseq _ _ _ _ hs (by intro t ht; change t=s at ht; subst t; rfl)
  have hg : prim_state_graph_matches s.graph_in_state s := rfl
  Exists ([] : List (List Int)) l_visited_2 l_lowcost_2 l_vertex_parent_2 l_edge_parent_2 s s.graph_in_state
  sep_apply (naive_C_Rules.PtrArray.undef_full_to_undef_seg retval n)
  entailer!
  sep_apply_right (empty_matrix retval)
  entailer!


theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_19_2_running : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_19_2_running := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_19_2_running
  left
  intro matrix g src X n graph l_visited l_lowcost l_vertex_parent l_edge_parent s_after i minIndex min l_visited_2 l_lowcost_2 l_vertex_parent_2 l_edge_parent_2 s i_2 visited lowcost vertex_parent retval PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.PtrArray.undef_full retval n)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited_2)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
  ** (naive_C_Rules.IntArray.full vertex_parent n l_vertex_parent_2)
|--
  EX result_matrix : (List (List Int)), EX l_visited_3 : (List Int), EX l_lowcost_3 : (List Int), EX l_vertex_parent_3 : (List Int), EX l_edge_parent_3 : (List E), EX s_after_2 : St, EX rg : G,
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ ((state_vertex_count (s_after_2)) = n) ” &&
  “ (prim_state_graph_matches rg s_after_2) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent_3) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_3 l_edge_parent_3) ” &&
  “ (result_matrix = (inf_matrix ((0 : Int)) (n) (1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (naive_C_Rules.PtrArray.undef_seg retval (0 : Int) n)
  ** (naive_C_Rules.IntPtrArray2.full retval (0 : Int) result_matrix)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited_3)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_3)
  ** (naive_C_Rules.IntArray.full vertex_parent n l_vertex_parent_3)
  prop_apply (graph_model n g graph matrix)
  pureIntros
  have hm : adjacency_matrix_model n matrix g 1000000000 := by assumption
  have hs := Prim2_loop_finish n matrix g 1000000000 i_2 X s PreH10.prim_graph_valid hm PreH2 PreH4 PreH20
  have hs' : safeExec (prim_state_graph_matches s.graph_in_state) (MonadLib.StateRelMonad.ret ()) X :=
    safeExec_conseq _ _ _ _ hs (by intro t ht; change t=s at ht; subst t; rfl)
  have hg : prim_state_graph_matches s.graph_in_state s := rfl
  Exists ([] : List (List Int)) l_visited_2 l_lowcost_2 l_vertex_parent_2 l_edge_parent_2 s s.graph_in_state
  sep_apply (naive_C_Rules.PtrArray.undef_full_to_undef_seg retval n)
  entailer!
  sep_apply_right (empty_matrix retval)
  entailer!


theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_20_running : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_20_running := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_20_running
  left
  intro matrix g src X n graph result_matrix l_visited l_lowcost l_vertex_parent l_edge_parent s_after rg i mst visited lowcost vertex_parent retval PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (((mst + (i * sizeof(PTR)))) # Ptr |-> (retval))
  ** (naive_C_Rules.PtrArray.undef_seg mst (i + 1) n)
  ** (naive_C_Rules.IntArray.undef_full retval n)
  ** (naive_C_Rules.IntPtrArray2.full mst i result_matrix)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
  ** (naive_C_Rules.IntArray.full vertex_parent n l_vertex_parent)
|--
  EX result_matrix_2 : (List (List Int)), EX row_ptr : Int, EX row_prefix : (List Int), EX l_visited_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_after_2 : St, EX rg_2 : G,
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ ((state_vertex_count (s_after_2)) = n) ” &&
  “ (prim_state_graph_matches rg_2 s_after_2) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (result_matrix_2 = (inf_matrix (i) (n) (1000000000))) ” &&
  “ (row_prefix = ((@repeat_Z Int) (1000000000) ((0 : Int)))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (naive_C_Rules.IntPtrArray2.full mst i result_matrix_2)
  ** (naive_C_Rules.PtrArray.undef_seg mst (i + 1) n)
  ** (((mst + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.IntArray.seg row_ptr (0 : Int) (0 : Int) row_prefix)
  ** (naive_C_Rules.IntArray.undef_seg row_ptr (0 : Int) n)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited_2)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
  ** (naive_C_Rules.IntArray.full vertex_parent n l_vertex_parent_2)
  sep_apply (naive_C_Rules.IntArray.undef_full_to_undef_seg retval n)
  Exists result_matrix retval ([] : List Int) l_visited l_lowcost l_vertex_parent l_edge_parent s_after rg
  entailer!


theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_21_running : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_21_running := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_21_running
  left
  intro matrix g src X n graph result_matrix row_ptr row_prefix l_visited l_lowcost l_vertex_parent l_edge_parent s_after rg j i mst visited lowcost vertex_parent PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.seg row_ptr (0 : Int) (j + 1) (row_prefix ++ (1000000000 :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg row_ptr (j + 1) n)
  ** (naive_C_Rules.IntPtrArray2.full mst i result_matrix)
  ** (naive_C_Rules.PtrArray.undef_seg mst (i + 1) n)
  ** (((mst + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
  ** (naive_C_Rules.IntArray.full vertex_parent n l_vertex_parent)
|--
  EX result_matrix_2 : (List (List Int)), EX row_ptr_2 : Int, EX row_prefix_2 : (List Int), EX l_visited_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_after_2 : St, EX rg_2 : G,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ ((state_vertex_count (s_after_2)) = n) ” &&
  “ (prim_state_graph_matches rg_2 s_after_2) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (result_matrix_2 = (inf_matrix (i) (n) (1000000000))) ” &&
  “ (row_prefix_2 = ((@repeat_Z Int) (1000000000) ((j + 1)))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (naive_C_Rules.IntPtrArray2.full mst i result_matrix_2)
  ** (naive_C_Rules.PtrArray.undef_seg mst (i + 1) n)
  ** (((mst + (i * sizeof(PTR)))) # Ptr |-> (row_ptr_2))
  ** (naive_C_Rules.IntArray.seg row_ptr_2 (0 : Int) (j + 1) row_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg row_ptr_2 (j + 1) n)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited_2)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
  ** (naive_C_Rules.IntArray.full vertex_parent n l_vertex_parent_2)
  have he : row_prefix ++ [1000000000] = repeat_Z 1000000000 (j+1) := by
    rw [PreH18]
    unfold repeat_Z
    have hj : (j+1).toNat=j.toNat+1 := by omega
    rw [hj,List.replicate_succ']
  Exists result_matrix row_ptr (row_prefix ++ [1000000000]) l_visited l_lowcost l_vertex_parent l_edge_parent s_after rg
  entailer!


theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_22_running : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_22_running := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_22_running
  left
  intro matrix g src X n graph result_matrix row_ptr row_prefix l_visited l_lowcost l_vertex_parent l_edge_parent s_after rg j i mst visited lowcost vertex_parent PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntPtrArray2.full mst i result_matrix)
  ** (naive_C_Rules.PtrArray.undef_seg mst (i + 1) n)
  ** (((mst + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.IntArray.seg row_ptr (0 : Int) j row_prefix)
  ** (naive_C_Rules.IntArray.undef_seg row_ptr j n)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
  ** (naive_C_Rules.IntArray.full vertex_parent n l_vertex_parent)
|--
  EX result_matrix_2 : (List (List Int)), EX l_visited_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_after_2 : St, EX rg_2 : G,
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ ((state_vertex_count (s_after_2)) = n) ” &&
  “ (prim_state_graph_matches rg_2 s_after_2) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (result_matrix_2 = (inf_matrix ((i + 1)) (n) (1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (naive_C_Rules.PtrArray.undef_seg mst (i + 1) n)
  ** (naive_C_Rules.IntPtrArray2.full mst (i + 1) result_matrix_2)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited_2)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
  ** (naive_C_Rules.IntArray.full vertex_parent n l_vertex_parent_2)
  have hj : j=n := by omega
  subst j
  have hl : Zlength row_prefix=n := by
    rw [PreH18]
    simp only [repeat_Z,Zlength,List.length_replicate,Int.ofNat_eq_coe,Int.toNat_of_nonneg (by omega : 0≤n)]
  have hr : result_matrix ++ [row_prefix] = inf_matrix (i+1) n 1000000000 := by
    rw [PreH17,PreH18]
    unfold inf_matrix
    have hi : (i+1).toNat=i.toNat+1 := by omega
    rw [hi,List.replicate_succ']
  sep_apply (naive_C_Rules.IntArray.undef_seg_empty row_ptr n).1
  sep_apply (naive_C_Rules.IntArray.seg_to_full row_ptr 0 n row_prefix)
  simp only [Int.zero_mul,Int.add_zero,Int.sub_zero]
  have happ := append_matrix_row mst i row_ptr result_matrix row_prefix (by omega)
  rw [hl] at happ
  sep_apply happ
  Exists (result_matrix++[row_prefix]) l_visited l_lowcost l_vertex_parent l_edge_parent s_after rg
  entailer!


theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_23_running : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_23_running := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_23_running
  left
  intro matrix g src X n graph result_matrix l_visited l_lowcost l_vertex_parent l_edge_parent s_after rg i mst visited lowcost vertex_parent PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.PtrArray.undef_seg mst i n)
  ** (naive_C_Rules.IntPtrArray2.full mst i result_matrix)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
  ** (naive_C_Rules.IntArray.full vertex_parent n l_vertex_parent)
|--
  EX result_matrix_2 : (List (List Int)), EX l_visited_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_after_2 : St, EX rg_2 : G,
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ ((state_vertex_count (s_after_2)) = n) ” &&
  “ (prim_state_graph_matches rg_2 s_after_2) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (result_matrix_parent_prefix g src matrix result_matrix_2 l_vertex_parent_2 l_edge_parent_2 1000000000 (0 : Int)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntPtrArray2.full mst n result_matrix_2)
  ** (naive_C_Rules.IntArray.full visited n l_visited_2)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
  ** (naive_C_Rules.IntArray.full vertex_parent n l_vertex_parent_2)
  have hi : i=n := by omega
  subst i
  prop_apply (graph_model n g graph matrix)
  pureIntros
  have hm : adjacency_matrix_model n matrix g 1000000000 := by assumption
  have hp := result_matrix_parent_prefix_zero_inf_matrix n matrix g src l_vertex_parent l_edge_parent 1000000000 (by omega) hm PreH14
  have hp' : result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 0 := by simpa only [PreH15] using hp
  Exists result_matrix l_visited l_lowcost l_vertex_parent l_edge_parent s_after rg
  sep_apply (naive_C_Rules.PtrArray.undef_seg_empty mst n).1
  entailer!


theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_24_running : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_24_running := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_24_running
  left
  intro matrix g src X n graph result_matrix l_visited l_lowcost l_vertex_parent l_edge_parent s_after rg i mst visited lowcost vertex_parent __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full vertex_parent n l_vertex_parent)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntPtrArray2.full mst n result_matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
|--
  EX result_matrix_2 : (List (List Int)), EX l_visited_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_after_2 : St, EX rg_2 : G, EX row_ptr : Int,
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (Znth i l_vertex_parent (0 : Int))) ” &&
  “ ((Znth i l_vertex_parent (0 : Int)) < n) ” &&
  “ ((Znth i l_vertex_parent (0 : Int)) = (Znth i l_vertex_parent_2 (0 : Int))) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ ((state_vertex_count (s_after_2)) = n) ” &&
  “ (prim_state_graph_matches rg_2 s_after_2) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (result_matrix_parent_prefix g src matrix result_matrix_2 l_vertex_parent_2 l_edge_parent_2 1000000000 i) ” &&
  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (naive_C_Rules.IntPtrArray2.missing_i graph n (Znth i l_vertex_parent (0 : Int)) row_ptr matrix)
  ** (((graph + ((Znth i l_vertex_parent (0 : Int)) * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.IntArray.full row_ptr n (Znth (Znth i l_vertex_parent (0 : Int)) matrix __default))
  ** (naive_C_Rules.IntPtrArray2.full mst n result_matrix_2)
  ** (naive_C_Rules.IntArray.full visited n l_visited_2)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
  ** (naive_C_Rules.IntArray.full vertex_parent n l_vertex_parent_2)
  unfold GraphMatrixPtr.store_graph
  pureIntros
  have hm : adjacency_matrix_model n matrix g 1000000000 := by assumption
  have hp : 0≤Znth i l_vertex_parent 0 ∧ Znth i l_vertex_parent 0<n := by omega
  rw [Znth_indep matrix (Znth i l_vertex_parent 0) __default [] (by rw [hm.1.1]; exact hp)]
  sep_apply (naive_C_Rules.IntPtrArray2.full_split_to_missing_i graph (Znth i l_vertex_parent 0) n matrix hp)
  Intros rp
  have hl := hm.1.2 (Znth i l_vertex_parent 0) hp
  Exists result_matrix l_visited l_lowcost l_vertex_parent l_edge_parent s_after rg rp
  entailer!
  all_goals first | (simp only [hl]; cancel)


theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_25_running : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_25_running := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_25_running
  left
  intro matrix g src X n graph result_matrix l_visited l_lowcost l_vertex_parent l_edge_parent s_after rg row_ptr i p mst visited lowcost vertex_parent __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full row_ptr n (Znth p matrix __default))
  ** (naive_C_Rules.IntPtrArray2.missing_i graph n p row_ptr matrix)
  ** (((graph + (p * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.IntPtrArray2.full mst n result_matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
  ** (naive_C_Rules.IntArray.full vertex_parent n l_vertex_parent)
|--
  EX result_matrix_2 : (List (List Int)), EX l_visited_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_after_2 : St, EX rg_2 : G, EX mst_row : Int,
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p < n) ” &&
  “ ((Znth i (Znth p matrix __default) (0 : Int)) = (Znth i (Znth p matrix __default) (0 : Int))) ” &&
  “ (p = (Znth i l_vertex_parent_2 (0 : Int))) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ ((state_vertex_count (s_after_2)) = n) ” &&
  “ (prim_state_graph_matches rg_2 s_after_2) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (result_matrix_parent_prefix g src matrix result_matrix_2 l_vertex_parent_2 l_edge_parent_2 1000000000 i) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntPtrArray2.missing_i mst n p mst_row result_matrix_2)
  ** (((mst + (p * sizeof(PTR)))) # Ptr |-> (mst_row))
  ** (naive_C_Rules.IntArray.full mst_row n (Znth p result_matrix_2 __default))
  ** (naive_C_Rules.IntArray.full visited n l_visited_2)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
  ** (naive_C_Rules.IntArray.full vertex_parent n l_vertex_parent_2)
  have hm : adjacency_matrix_model n matrix g 1000000000 := PreH18
  have hr : adjacency_matrix_shape n result_matrix := by simpa only [hm.1.1] using PreH17.1
  have hp : 0≤p ∧ p<n := by omega
  rw [Znth_indep matrix p __default [] (by rw [hm.1.1]; exact hp)]
  have hmrow := naive_C_Rules.IntPtrArray2.missing_i_merge_to_full graph p n row_ptr matrix (Znth p matrix []) hp
  have hl := hm.1.2 p hp
  simp only [hl] at hmrow
  sep_apply hmrow
  rw [replace_Znth_Znth]
  sep_apply (graph_intro n g graph matrix hm)
  sep_apply (naive_C_Rules.IntPtrArray2.full_split_to_missing_i mst p n result_matrix hp)
  Intros rp
  have hrl := hr.2 p hp
  Exists result_matrix l_visited l_lowcost l_vertex_parent l_edge_parent s_after rg rp
  rw [Znth_indep result_matrix p __default [] (by rw [hr.1]; exact hp)]
  entailer!
  all_goals simp only [hrl] <;> cancel


theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_26_running : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_26_running := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_26_running
  left
  intro matrix g src X n graph result_matrix l_visited l_lowcost l_vertex_parent l_edge_parent s_after rg mst_row i p w mst visited lowcost vertex_parent __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full mst_row n ((@replace_Znth Int) (i) (w) ((Znth p result_matrix __default))))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntPtrArray2.missing_i mst n p mst_row result_matrix)
  ** (((mst + (p * sizeof(PTR)))) # Ptr |-> (mst_row))
  ** (naive_C_Rules.IntArray.full visited n l_visited)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
  ** (naive_C_Rules.IntArray.full vertex_parent n l_vertex_parent)
|--
  EX result_matrix_2 : (List (List Int)), EX l_visited_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_after_2 : St, EX rg_2 : G, EX mst_row_2 : Int,
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p < n) ” &&
  “ (w = (Znth i (Znth p matrix __default) (0 : Int))) ” &&
  “ (p = (Znth i l_vertex_parent_2 (0 : Int))) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ ((state_vertex_count (s_after_2)) = n) ” &&
  “ (prim_state_graph_matches rg_2 s_after_2) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (result_matrix_parent_prefix g src matrix result_matrix_2 l_vertex_parent_2 l_edge_parent_2 1000000000 i) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntPtrArray2.missing_i mst n i mst_row_2 (set_matrix_entry (result_matrix_2) (p) (i) (w)))
  ** (((mst + (i * sizeof(PTR)))) # Ptr |-> (mst_row_2))
  ** (naive_C_Rules.IntArray.full mst_row_2 n (Znth i (set_matrix_entry (result_matrix_2) (p) (i) (w)) __default))
  ** (naive_C_Rules.IntArray.full visited n l_visited_2)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
  ** (naive_C_Rules.IntArray.full vertex_parent n l_vertex_parent_2)
  prop_apply (graph_model n g graph matrix)
  pureIntros
  have hm : adjacency_matrix_model n matrix g 1000000000 := by assumption
  have hr : adjacency_matrix_shape n result_matrix := by simpa only [hm.1.1] using PreH18.1
  have hp : 0≤p ∧ p<n := by omega
  have hi : 0≤i ∧ i<n := by omega
  have hs := set_matrix_entry_shape n result_matrix p i w hr hp hi
  rw [Znth_indep result_matrix p __default [] (by rw [hr.1]; exact hp)]
  have hmerge := naive_C_Rules.IntPtrArray2.missing_i_merge_to_full mst p n mst_row result_matrix (replace_Znth i w (Znth p result_matrix [])) hp
  simp only [Zlength_replace_Znth,hr.2 p hp] at hmerge
  sep_apply hmerge
  rw [←show set_matrix_entry result_matrix p i w = replace_Znth p (replace_Znth i w (Znth p result_matrix [])) result_matrix from rfl]
  sep_apply (naive_C_Rules.IntPtrArray2.full_split_to_missing_i mst i n (set_matrix_entry result_matrix p i w) hi)
  Intros rp
  have hl := hs.2 i hi
  Exists result_matrix l_visited l_lowcost l_vertex_parent l_edge_parent s_after rg rp
  rw [Znth_indep (set_matrix_entry result_matrix p i w) i __default [] (by rw [hs.1]; exact hi)]
  entailer!
  all_goals simp only [hl] <;> cancel


theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_27_running : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_27_running := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_27_running
  left
  intro matrix g src X n graph result_matrix l_visited l_lowcost l_vertex_parent l_edge_parent s_after rg mst_row i p w mst visited lowcost vertex_parent __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full mst_row n ((@replace_Znth Int) (p) (w) ((Znth i (set_matrix_entry (result_matrix) (p) (i) (w)) __default))))
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntPtrArray2.missing_i mst n i mst_row (set_matrix_entry (result_matrix) (p) (i) (w)))
  ** (((mst + (i * sizeof(PTR)))) # Ptr |-> (mst_row))
  ** (naive_C_Rules.IntArray.full visited n l_visited)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
  ** (naive_C_Rules.IntArray.full vertex_parent n l_vertex_parent)
|--
  EX result_matrix_2 : (List (List Int)), EX l_visited_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_after_2 : St, EX rg_2 : G,
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p < n) ” &&
  “ (w = (Znth i (Znth p matrix __default) (0 : Int))) ” &&
  “ (p = (Znth i l_vertex_parent_2 (0 : Int))) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ ((state_vertex_count (s_after_2)) = n) ” &&
  “ (prim_state_graph_matches rg_2 s_after_2) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (result_matrix_parent_prefix g src matrix (set_undirected_matrix_entry (result_matrix_2) (p) (i) (w)) l_vertex_parent_2 l_edge_parent_2 1000000000 (i + 1)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntPtrArray2.full mst n (set_undirected_matrix_entry (result_matrix_2) (p) (i) (w)))
  ** (naive_C_Rules.IntArray.full visited n l_visited_2)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
  ** (naive_C_Rules.IntArray.full vertex_parent n l_vertex_parent_2)
  prop_apply (graph_model n g graph matrix)
  pureIntros
  have hm : adjacency_matrix_model n matrix g 1000000000 := by assumption
  have hr : adjacency_matrix_shape n result_matrix := by simpa only [hm.1.1] using PreH18.1
  have hp : 0≤p ∧ p<n := by omega
  have hi : 0≤i ∧ i<n := by omega
  have hs := set_matrix_entry_shape n result_matrix p i w hr hp hi
  have hid := (PreH17 i (adjacency_matrix_vertex_in_graph n matrix g 1000000000 i hm hi)).1
  have hd := Znth_indep l_vertex_parent i 0 (-1) hid
  have hmi := Znth_indep matrix p __default [] (by rw [hm.1.1]; exact hp)
  have hstep := result_matrix_parent_prefix_step n matrix result_matrix g src l_vertex_parent l_edge_parent 1000000000 i p w hm PreH18 hi hp (by simpa only [hd] using PreH6) (by simpa only [matrix_entry,hmi] using PreH5)
  rw [Znth_indep (set_matrix_entry result_matrix p i w) i __default [] (by rw [hs.1]; exact hi)]
  have hmerge := naive_C_Rules.IntPtrArray2.missing_i_merge_to_full mst i n mst_row (set_matrix_entry result_matrix p i w) (replace_Znth p w (Znth i (set_matrix_entry result_matrix p i w) [])) hi
  simp only [Zlength_replace_Znth,hs.2 i hi] at hmerge
  sep_apply hmerge
  Exists result_matrix l_visited l_lowcost l_vertex_parent l_edge_parent s_after rg
  entailer!


theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_28_1_running : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_28_1_running := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_28_1_running
  left
  intro matrix g src X n graph result_matrix l_visited l_lowcost l_vertex_parent l_edge_parent s_after rg i p w mst visited lowcost vertex_parent __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntPtrArray2.full mst n (set_undirected_matrix_entry (result_matrix) (p) (i) (w)))
  ** (naive_C_Rules.IntArray.full visited n l_visited)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
  ** (naive_C_Rules.IntArray.full vertex_parent n l_vertex_parent)
|--
  EX result_matrix_2 : (List (List Int)), EX l_visited_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_after_2 : St, EX rg_2 : G,
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ ((state_vertex_count (s_after_2)) = n) ” &&
  “ (prim_state_graph_matches rg_2 s_after_2) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (result_matrix_parent_prefix g src matrix result_matrix_2 l_vertex_parent_2 l_edge_parent_2 1000000000 (i + 1)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntPtrArray2.full mst n result_matrix_2)
  ** (naive_C_Rules.IntArray.full visited n l_visited_2)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
  ** (naive_C_Rules.IntArray.full vertex_parent n l_vertex_parent_2)
  Exists (set_undirected_matrix_entry result_matrix p i w) l_visited l_lowcost l_vertex_parent l_edge_parent s_after rg
  entailer!


theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_28_2_running : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_28_2_running := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_28_2_running
  left
  intro matrix g src X n graph result_matrix l_visited l_lowcost l_vertex_parent l_edge_parent s_after rg i mst visited lowcost vertex_parent PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full vertex_parent n l_vertex_parent)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntPtrArray2.full mst n result_matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
|--
  EX result_matrix_2 : (List (List Int)), EX l_visited_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_after_2 : St, EX rg_2 : G,
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ ((state_vertex_count (s_after_2)) = n) ” &&
  “ (prim_state_graph_matches rg_2 s_after_2) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (result_matrix_parent_prefix g src matrix result_matrix_2 l_vertex_parent_2 l_edge_parent_2 1000000000 (i + 1)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntPtrArray2.full mst n result_matrix_2)
  ** (naive_C_Rules.IntArray.full visited n l_visited_2)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
  ** (naive_C_Rules.IntArray.full vertex_parent n l_vertex_parent_2)
  prop_apply (graph_model n g graph matrix)
  pureIntros
  have hm : adjacency_matrix_model n matrix g 1000000000 := by assumption
  have hi : 0≤i ∧ i<n := by omega
  have hid := (PreH15 i (adjacency_matrix_vertex_in_graph n matrix g 1000000000 i hm hi)).1
  have hd := Znth_indep l_vertex_parent i 0 (-1) hid
  have hp := result_matrix_parent_prefix_skip_invalid_parent n matrix result_matrix g src l_vertex_parent l_edge_parent 1000000000 i hm PreH16 hi (by rw [←hd]; omega)
  Exists result_matrix l_visited l_lowcost l_vertex_parent l_edge_parent s_after rg
  entailer!


theorem proof_of_prim_adjacency_matrix_return_matrix_entail_wit_28_3_running : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_28_3_running := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_entail_wit_28_3_running
  left
  intro matrix g src X n graph result_matrix l_visited l_lowcost l_vertex_parent l_edge_parent s_after rg i mst visited lowcost vertex_parent PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full vertex_parent n l_vertex_parent)
  ** (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntPtrArray2.full mst n result_matrix)
  ** (naive_C_Rules.IntArray.full visited n l_visited)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
|--
  EX result_matrix_2 : (List (List Int)), EX l_visited_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_vertex_parent_2 : (List Int), EX l_edge_parent_2 : (List E), EX s_after_2 : St, EX rg_2 : G,
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((n * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (prim_input_weight_bound n 1000000000) ” &&
  “ (PrimEnv g src) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ ((state_vertex_count (s_after_2)) = n) ” &&
  “ (prim_state_graph_matches rg_2 s_after_2) ” &&
  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2) ” &&
  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2) ” &&
  “ (result_matrix_parent_prefix g src matrix result_matrix_2 l_vertex_parent_2 l_edge_parent_2 1000000000 (i + 1)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntPtrArray2.full mst n result_matrix_2)
  ** (naive_C_Rules.IntArray.full visited n l_visited_2)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
  ** (naive_C_Rules.IntArray.full vertex_parent n l_vertex_parent_2)
  prop_apply (graph_model n g graph matrix)
  pureIntros
  have hm : adjacency_matrix_model n matrix g 1000000000 := by assumption
  have hi : 0≤i ∧ i<n := by omega
  have hid := (PreH16 i (adjacency_matrix_vertex_in_graph n matrix g 1000000000 i hm hi)).1
  have hd := Znth_indep l_vertex_parent i 0 (-1) hid
  have hp := result_matrix_parent_prefix_skip_invalid_parent n matrix result_matrix g src l_vertex_parent l_edge_parent 1000000000 i hm PreH17 hi (by rw [←hd]; omega)
  Exists result_matrix l_visited l_lowcost l_vertex_parent l_edge_parent s_after rg
  entailer!


theorem proof_of_prim_adjacency_matrix_return_matrix_return_wit_1_running : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_return_wit_1_running := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_return_wit_1_running
  left
  intro matrix g src X n graph l_vertex_parent result_matrix l_edge_parent s_after rg i mst PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16
  change (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntPtrArray2.full mst n result_matrix)
|--
  EX rg_2 : G, EX result_matrix_2 : (List (List Int)),
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ” &&
  “ (prim_result_matrix_matches result_matrix_2 rg_2 1000000000) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix)
  ** (naive_C_Rules.IntPtrArray2.full mst n result_matrix_2)
  have hi : i=n := by omega
  subst i
  prop_apply (graph_model n g graph matrix)
  pureIntros
  have hm : adjacency_matrix_model n matrix g 1000000000 := by assumption
  have hr := prim_result_matrix_matches_from_parent_prefix n matrix result_matrix g rg 1000000000 src s_after l_vertex_parent l_edge_parent hm PreH10 PreH11 PreH12 PreH13 PreH14 PreH15
  Exists rg result_matrix
  entailer!


theorem proof_of_prim_adjacency_matrix_return_matrix_low_level_spec_entail_high_level_spec : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_low_level_spec_entail_high_level_spec := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_goal.prim_adjacency_matrix_return_matrix_low_level_spec_entail_high_level_spec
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
  Intros rg result_matrix
  pureIntros
  have hr:safeExec (prim_state_graph_matches rg) (MonadLib.StateRelMonad.ret ()) X:=by assumption
  obtain ⟨st,hst,ht⟩:=hr
  have hresult:return_is_mst g rg:=by
    have hh:=ht () st ⟨rfl,rfl⟩
    change return_is_mst g st.graph_in_state at hh
    change st.graph_in_state=rg at hst
    exact hst ▸ hh
  Exists rg result_matrix
  entailer!


end SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_proof_manual
