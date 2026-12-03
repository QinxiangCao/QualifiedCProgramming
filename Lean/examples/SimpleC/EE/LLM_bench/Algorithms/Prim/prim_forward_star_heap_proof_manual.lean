import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_mst_lib
import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal
import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_proof_lib
import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_proof_auto
import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_proof_lib

set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_proof_manual

open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_lib
open GraphLib MonadLib.StateRelMonad
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

open SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_lib
open SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_lib

private theorem keep_array_length (p n : Int) (xs : List Int) :
    naive_C_Rules.IntArray.full p n xs |-- “ Zlength xs = n ” && naive_C_Rules.IntArray.full p n xs := by
  intro heap h
  exact ⟨naive_C_Rules.IntArray.full_Zlength p n xs heap h,h⟩

private theorem keep_heap_bound (key data pos n cap size : Int) (M : partial_map) :
    store_heap key data pos n cap M size |-- “ size ≤ n ” && store_heap key data pos n cap M size := by
  unfold store_heap
  Intros keys vals positions
  pureIntros
  have hr : heap_representation M keys vals positions n size := by assumption
  have hb := heap_representation_size_le_data_bound hr
  Exists keys vals positions
  entailer!

private theorem keep_heap_positive (key data pos n cap size v k : Int) (M : partial_map)
    (hp : partial_map_present M v k) :
    store_heap key data pos n cap M size |-- “ 0 < size ” && store_heap key data pos n cap M size := by
  unfold store_heap
  Intros keys vals positions
  pureIntros
  have hr : heap_representation M keys vals positions n size := by assumption
  have hb := heap_representation_present_size_positive hr hp
  Exists keys vals positions
  entailer!

theorem proof_of_prim_forward_star_heap_entail_wit_1 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_1
  right
  intro lf lt lw g src X n m retval retval_2 retval_3 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13
  change (naive_C_Rules.IntArray.undef_full retval_3 (2 * m))
  ** (naive_C_Rules.IntArray.undef_full retval_2 (2 * m))
  ** (naive_C_Rules.IntArray.undef_full retval (2 * m))
|--
  EX l_from_new_prefix : (List Int), EX l_to_new_prefix : (List Int), EX l_weight_new_prefix : (List Int),
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph_prefix (0 : Int) g l_from_new_prefix l_to_new_prefix l_weight_new_prefix) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (naive_C_Rules.IntArray.seg retval (0 : Int) (2 * (0 : Int)) l_from_new_prefix)
  ** (naive_C_Rules.IntArray.undef_seg retval (2 * (0 : Int)) (2 * m))
  ** (naive_C_Rules.IntArray.seg retval_2 (0 : Int) (2 * (0 : Int)) l_to_new_prefix)
  ** (naive_C_Rules.IntArray.undef_seg retval_2 (2 * (0 : Int)) (2 * m))
  ** (naive_C_Rules.IntArray.seg retval_3 (0 : Int) (2 * (0 : Int)) l_weight_new_prefix)
  ** (naive_C_Rules.IntArray.undef_seg retval_3 (2 * (0 : Int)) (2 * m))
  have hm := array_graph_edge_count PreH11
  have hp := directed_array_graph_prefix_0_nil g (by omega)
  Exists ([] : List Int) ([] : List Int) ([] : List Int)
  simp only [Int.mul_zero]
  sep_apply (naive_C_Rules.IntArray.undef_full_to_undef_seg retval (2*m))
  sep_apply (naive_C_Rules.IntArray.undef_full_to_undef_seg retval_2 (2*m))
  sep_apply (naive_C_Rules.IntArray.undef_full_to_undef_seg retval_3 (2*m))
  sep_apply_right (naive_C_Rules.IntArray.seg_empty retval 0 0).2
  sep_apply_right (naive_C_Rules.IntArray.seg_empty retval_2 0 0).2
  sep_apply_right (naive_C_Rules.IntArray.seg_empty retval_3 0 0).2
  entailer!



theorem proof_of_prim_forward_star_heap_entail_wit_2 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_2
  right
  intro lf lt lw g src X n m l_from_new_prefix l_to_new_prefix l_weight_new_prefix i from_new to_new weight_new PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17
  change (naive_C_Rules.IntArray.seg weight_new (0 : Int) (((2 * i) + 1) + 1) ((l_weight_new_prefix ++ ((Znth i lw (0 : Int)) :: (@List.nil Int))) ++ ((Znth i lw (0 : Int)) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.seg to_new (0 : Int) (((2 * i) + 1) + 1) ((l_to_new_prefix ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))) ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.seg from_new (0 : Int) (((2 * i) + 1) + 1) ((l_from_new_prefix ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))) ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))))
|--
  EX l_from_new_prefix_2 : (List Int), EX l_to_new_prefix_2 : (List Int), EX l_weight_new_prefix_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph_prefix (i + 1) g l_from_new_prefix_2 l_to_new_prefix_2 l_weight_new_prefix_2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (naive_C_Rules.IntArray.seg from_new (0 : Int) (2 * (i + 1)) l_from_new_prefix_2)
  ** (naive_C_Rules.IntArray.seg to_new (0 : Int) (2 * (i + 1)) l_to_new_prefix_2)
  ** (naive_C_Rules.IntArray.seg weight_new (0 : Int) (2 * (i + 1)) l_weight_new_prefix_2)
  have hp := directed_array_graph_prefix_snoc PreH14 PreH16 ⟨PreH9, PreH1⟩
  Exists ((l_from_new_prefix ++ [Znth i lf 0]) ++ [Znth i lt 0])
    ((l_to_new_prefix ++ [Znth i lt 0]) ++ [Znth i lf 0])
    ((l_weight_new_prefix ++ [Znth i lw 0]) ++ [Znth i lw 0])
  rw [show 2*i+1+1 = 2*(i+1) by omega]
  entailer!



theorem proof_of_prim_forward_star_heap_entail_wit_3 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_3 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_3
  right
  intro lf lt lw g src X n m l_from_new_prefix l_to_new_prefix l_weight_new_prefix i from_new to_new weight_new PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17
  change (naive_C_Rules.IntArray.seg from_new (0 : Int) (2 * i) l_from_new_prefix)
  ** (naive_C_Rules.IntArray.seg to_new (0 : Int) (2 * i) l_to_new_prefix)
  ** (naive_C_Rules.IntArray.seg weight_new (0 : Int) (2 * i) l_weight_new_prefix)
|--
  EX l_from_new : (List Int), EX l_to_new : (List Int), EX l_weight_new : (List Int),
  “ (((@repeat_Z Int) ((-1)) ((0 : Int))) = (@List.nil Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new l_to_new l_weight_new) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (naive_C_Rules.IntArray.full from_new ((@Zlength Int) (l_from_new)) l_from_new)
  ** (naive_C_Rules.IntArray.full to_new ((@Zlength Int) (l_to_new)) l_to_new)
  ** (naive_C_Rules.IntArray.full weight_new ((@Zlength Int) (l_weight_new)) l_weight_new)
  have hm := array_graph_edge_count PreH14
  have hp := directed_array_graph_prefix_finish PreH16 (by omega)
  have hz : repeat_Z (-1 : Int) 0 = [] := rfl
  have hi : i=m := by omega
  have hf := PreH16.2.1
  have ht := PreH16.2.2.1
  have hw := PreH16.2.2.2.1
  subst i
  Exists l_from_new_prefix l_to_new_prefix l_weight_new_prefix
  rw [hf,ht,hw]
  entailer!



theorem proof_of_prim_forward_star_heap_entail_wit_4 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_4 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_4
  right
  intro lf lt lw g src X n m l_from_new l_to_new l_weight_new i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17
  change TT && emp 
|--
  “ ((((@repeat_Z Int) ((-1)) (i)) ++ ((-1) :: (@List.nil Int))) = ((@repeat_Z Int) ((-1)) ((i + 1)))) ”
  &&  emp
  have hr : repeat_Z (-1 : Int) i ++ [-1] = repeat_Z (-1) (i+1) :=
    (naive_C_Rules.repeat_Z_tail (-1) i PreH9).symm
  entailer!



theorem proof_of_prim_forward_star_heap_entail_wit_5 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_5 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_5
  right
  intro lf lt lw g src X n m l_from_new l_to_new l_weight_new i from_new to_new weight_new PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17
  change (naive_C_Rules.IntArray.full from_new ((@Zlength Int) (l_from_new)) l_from_new)
  ** (naive_C_Rules.IntArray.full to_new ((@Zlength Int) (l_to_new)) l_to_new)
  ** (naive_C_Rules.IntArray.full weight_new ((@Zlength Int) (l_weight_new)) l_weight_new)
|--
  EX l_from_new_2 : (List Int), EX l_to_new_2 : (List Int), EX l_weight_new_2 : (List Int),
  “ (((@repeat_Z Int) ((-1)) ((0 : Int))) = (@List.nil Int)) ” &&
  “ (((@repeat_Z Int) ((-1)) (i)) = ((@repeat_Z Int) ((-1)) (n))) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (2 * m)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (naive_C_Rules.IntArray.full from_new (2 * m) l_from_new_2)
  ** (naive_C_Rules.IntArray.full to_new (2 * m) l_to_new_2)
  ** (naive_C_Rules.IntArray.full weight_new (2 * m) l_weight_new_2)
  have hi : i = n := by omega
  have hz : repeat_Z (-1 : Int) 0 = [] := rfl
  subst i
  have hf := PreH16.2.1
  have ht := PreH16.2.2.1
  have hw := PreH16.2.2.2.1
  have hm := array_graph_edge_count PreH14
  rw [hm] at hf ht hw
  Exists l_from_new l_to_new l_weight_new
  rw [hf,ht,hw]
  entailer!



theorem proof_of_prim_forward_star_heap_entail_wit_6 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_6 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_6
  right
  intro lf lt lw g src X n m l_from_new l_to_new l_weight_new i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17
  change TT && emp 
|--
  “ ((((@repeat_Z Int) ((-1)) (i)) ++ ((-1) :: (@List.nil Int))) = ((@repeat_Z Int) ((-1)) ((i + 1)))) ”
  &&  emp
  have hr : repeat_Z (-1 : Int) i ++ [-1] = repeat_Z (-1) (i+1) :=
    (naive_C_Rules.repeat_Z_tail (-1) i PreH9).symm
  entailer!



theorem proof_of_prim_forward_star_heap_entail_wit_7 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_7 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_7
  right
  intro lf lt lw g src X n m l_from_new l_to_new l_weight_new i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17
  change TT && emp 
|--
  “ (first_link_matches_inserted_vertex_directed_edges g (0 : Int) l_from_new ((@repeat_Z Int) ((-1)) (n)) ((@repeat_Z Int) ((-1)) (i))) ”
  &&  emp
  have hm := array_graph_edge_count PreH14
  have hn := array_graph_vertex_count PreH14
  have hl1 : Zlength (repeat_Z (-1 : Int) n) = n := by
    simp only [repeat_Z, Zlength, List.length_replicate, Int.ofNat_eq_coe]; omega
  have hl2 : Zlength (repeat_Z (-1 : Int) i) = i := by
    simp only [repeat_Z, Zlength, List.length_replicate, Int.ofNat_eq_coe]; omega
  have hp := first_link_matches_inserted_vertex_directed_edges_empty
    (g := g) (f := l_from_new) (first := repeat_Z (-1) n) (link := repeat_Z (-1) i)
    (by omega) (by omega) (by
      intro v hv
      have hb := array_graph_vertex_range PreH14 hv
      exact Znth_repeat_lt 0 n.toNat v (-1) (by
        simp only [Int.ofNat_eq_coe, Int.toNat_of_nonneg (show 0 ≤ n by omega)]
        exact hb))
  entailer!



theorem proof_of_prim_forward_star_heap_entail_wit_8 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_8 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_8
  right
  intro lf lt lw g src X n m l_first l_link l_from_new l_to_new l_weight_new i from_new to_new weight_new PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18
  change (naive_C_Rules.IntArray.full from_new (2 * m) l_from_new)
  ** (naive_C_Rules.IntArray.full to_new (2 * m) l_to_new)
  ** (naive_C_Rules.IntArray.full weight_new (2 * m) l_weight_new)
|--
  EX l_from_new_2 : (List Int), EX l_to_new_2 : (List Int), EX l_weight_new_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < (2 * m)) ” &&
  “ ((Znth i l_from_new (0 : Int)) = ((@Znth Int) (i) (l_from_new_2) ((0 : Int)))) ” &&
  “ ((0 : Int) <= (Znth i l_from_new (0 : Int))) ” &&
  “ ((Znth i l_from_new (0 : Int)) < n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2) ” &&
  “ (first_link_matches_inserted_vertex_directed_edges g i l_from_new_2 l_first l_link) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (naive_C_Rules.IntArray.full from_new ((@Zlength Int) (l_from_new_2)) l_from_new_2)
  ** (naive_C_Rules.IntArray.full to_new ((@Zlength Int) (l_to_new_2)) l_to_new_2)
  ** (naive_C_Rules.IntArray.full weight_new ((@Zlength Int) (l_weight_new_2)) l_weight_new_2)
  have hb := directed_array_graph_from_range PreH14 PreH16 PreH11 PreH12 ⟨PreH9, PreH1⟩
  have hf := PreH16.2.1
  have ht := PreH16.2.2.1
  have hw := PreH16.2.2.2.1
  have hm := array_graph_edge_count PreH14
  rw [hm] at hf ht hw
  Exists l_from_new l_to_new l_weight_new
  rw [hf,ht,hw]
  entailer!



theorem proof_of_prim_forward_star_heap_entail_wit_9 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_9 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_9
  right
  intro lf lt lw g src X n m l_first l_link l_from_new l_to_new l_weight_new i u from_new to_new weight_new PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20
  change (naive_C_Rules.IntArray.full from_new ((@Zlength Int) (l_from_new)) l_from_new)
  ** (naive_C_Rules.IntArray.full to_new ((@Zlength Int) (l_to_new)) l_to_new)
  ** (naive_C_Rules.IntArray.full weight_new ((@Zlength Int) (l_weight_new)) l_weight_new)
|--
  EX l_from_new_2 : (List Int), EX l_to_new_2 : (List Int), EX l_weight_new_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (2 * m)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2) ” &&
  “ (first_link_matches_inserted_vertex_directed_edges g (i + 1) l_from_new_2 ((@replace_Znth Int) (u) (i) (l_first)) ((@replace_Znth Int) (i) ((Znth u l_first (0 : Int))) (l_link))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (naive_C_Rules.IntArray.full from_new (2 * m) l_from_new_2)
  ** (naive_C_Rules.IntArray.full to_new (2 * m) l_to_new_2)
  ** (naive_C_Rules.IntArray.full weight_new (2 * m) l_weight_new_2)
  have hn := array_graph_vertex_count PreH16
  have hm := array_graph_edge_count PreH16
  have hfirst : Zlength l_first = n := PreH19.1.trans hn
  have hlink : Zlength l_link = 2*m := by rw [PreH19.2.1, hm]
  have hu := array_graph_vertex_in PreH16 ⟨PreH11, PreH12⟩
  have hp := first_link_matches_inserted_vertex_directed_edges_insert PreH19 hu
    (by intro v hv; rw [hfirst]; exact array_graph_vertex_range PreH16 hv)
    (by rw [hlink]; exact ⟨PreH8, PreH9⟩) PreH10.symm
  have hf := PreH18.2.1
  have ht := PreH18.2.2.1
  have hw := PreH18.2.2.2.1
  have hm := array_graph_edge_count PreH16
  rw [hm] at hf ht hw
  Exists l_from_new l_to_new l_weight_new
  rw [hf,ht,hw]
  entailer!



theorem proof_of_prim_forward_star_heap_entail_wit_10 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_10 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_10
  right
  intro lf lt lw g src X n m l_first l_link l_from_new l_to_new l_weight_new i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18
  change TT && emp 
|--
  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link) ” &&
  “ (((@repeat_Z Int) (1000000000) ((0 : Int))) = (@List.nil Int)) ” &&
  “ (((@repeat_Z Int) ((0 : Int)) ((0 : Int))) = (@List.nil Int)) ” &&
  “ (((@repeat_Z Int) ((-1)) ((0 : Int))) = (@List.nil Int)) ”
  &&  emp
  have hm := array_graph_edge_count PreH14
  have hi : i = 2*graph_edge_count g := by omega
  have hp := first_link_matches_inserted_vertex_directed_edges_finish (hi ▸ PreH17)
  have h0 : repeat_Z (0 : Int) 0 = [] := rfl
  have h1 : repeat_Z (-1 : Int) 0 = [] := rfl
  have h2 : repeat_Z (1000000000 : Int) 0 = [] := rfl
  entailer!



theorem proof_of_prim_forward_star_heap_entail_wit_11 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_11 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_11
  right
  intro lf lt lw g src X n m l_first l_link l_from_new l_to_new l_weight_new i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18
  change TT && emp 
|--
  “ ((((@repeat_Z Int) ((-1)) (i)) ++ ((-1) :: (@List.nil Int))) = ((@repeat_Z Int) ((-1)) ((i + 1)))) ” &&
  “ ((((@repeat_Z Int) (1000000000) (i)) ++ (1000000000 :: (@List.nil Int))) = ((@repeat_Z Int) (1000000000) ((i + 1)))) ” &&
  “ ((((@repeat_Z Int) ((0 : Int)) (i)) ++ ((0 : Int) :: (@List.nil Int))) = ((@repeat_Z Int) ((0 : Int)) ((i + 1)))) ”
  &&  emp
  have h0 := (naive_C_Rules.repeat_Z_tail (0 : Int) i PreH9).symm
  have h1 := (naive_C_Rules.repeat_Z_tail (-1 : Int) i PreH9).symm
  have h2 := (naive_C_Rules.repeat_Z_tail (1000000000 : Int) i PreH9).symm
  entailer!



theorem proof_of_prim_forward_star_heap_entail_wit_12 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_12 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_12
  right
  intro lf lt lw g src X n m l_first l_link l_from_new l_to_new l_weight_new i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18
  change TT && emp 
|--
  “ (((@repeat_Z Int) (1000000000) (i)) = ((@repeat_Z Int) (1000000000) (n))) ” &&
  “ (((@repeat_Z Int) ((0 : Int)) (i)) = ((@repeat_Z Int) ((0 : Int)) (n))) ” &&
  “ (((@repeat_Z Int) ((-1)) (i)) = ((@repeat_Z Int) ((-1)) (n))) ” &&
  “ (((@repeat_Z Int) ((-1)) ((0 : Int))) = (@List.nil Int)) ”
  &&  emp
  have hi : i = n := by omega
  subst i
  have hz : repeat_Z (-1 : Int) 0 = [] := rfl
  entailer!



theorem proof_of_prim_forward_star_heap_entail_wit_13 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_13 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_13
  right
  intro lf lt lw g src X n m l_first l_link l_from_new l_to_new l_weight_new heap_capacity_2 heap_size pos_i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20
  change TT && emp 
|--
  “ ((((@repeat_Z Int) ((-1)) (pos_i)) ++ ((-1) :: (@List.nil Int))) = ((@repeat_Z Int) ((-1)) ((pos_i + 1)))) ”
  &&  emp
  have hr := (naive_C_Rules.repeat_Z_tail (-1 : Int) pos_i PreH11).symm
  entailer!


theorem proof_of_prim_forward_star_heap_entail_wit_14 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_14 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_14
  right
  intro lf lt lw g src X n m l_first l_link l_from_new l_to_new l_weight_new heap_capacity_2 heap_size pos_i heap_cost heap_vertex heap_pos PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20
  change (naive_C_Rules.IntArray.undef_seg heap_cost (0 : Int) heap_capacity_2)
  ** (naive_C_Rules.IntArray.undef_seg heap_vertex (0 : Int) heap_capacity_2)
  ** (naive_C_Rules.IntArray.seg heap_pos (0 : Int) pos_i ((@repeat_Z Int) ((-1)) (pos_i)))
|--
  EX queue_map_initial : partial_map,
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ (heap_size = (0 : Int)) ” &&
  “ (partial_map_absent partial_map_empty src) ” &&
  “ (prim_queue_map_initial partial_map_empty queue_map_initial src (0 : Int)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new l_to_new l_weight_new) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 partial_map_empty heap_size)
  have hi : pos_i = n := by omega
  subst pos_i
  subst heap_size
  have ha : partial_map_absent partial_map_empty src := rfl
  have hinit : prim_queue_map_initial partial_map_empty (partial_map_add partial_map_empty src 0) src 0 := ⟨rfl,rfl⟩
  have hp := heap_representation_empty n (by omega)
  Exists (partial_map_add partial_map_empty src 0)
  unfold store_heap
  Exists ([] : List Int) ([] : List Int) (repeat_Z (-1 : Int) n)
  entailer!

  change naive_C_Rules.IntArray.undef_seg heap_cost 0 heap_capacity_2 **
    (naive_C_Rules.IntArray.undef_seg heap_vertex 0 heap_capacity_2 **
    naive_C_Rules.IntArray.seg heap_pos 0 n (repeat_Z (-1) n)) |--
    naive_C_Rules.IntArray.full heap_cost 0 [] **
    (naive_C_Rules.IntArray.undef_seg heap_cost 0 heap_capacity_2 **
    (naive_C_Rules.IntArray.full heap_vertex 0 [] **
    (naive_C_Rules.IntArray.undef_seg heap_vertex 0 heap_capacity_2 **
    naive_C_Rules.IntArray.full heap_pos n (repeat_Z (-1) n))))
  sep_apply_right (naive_C_Rules.IntArray.full_empty heap_cost 0).2
  sep_apply_right (naive_C_Rules.IntArray.full_empty heap_vertex 0).2
  entailer!

theorem proof_of_prim_forward_star_heap_entail_wit_15 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_15 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_15
  right
  intro lf lt lw g src X n m queue_map_empty l_first l_link l_from_new l_to_new l_weight_new queue_map_initial heap_capacity_2 heap_size PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20
  change TT && emp 
|--
  EX queue_map : partial_map, EX s : St,
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= ((0 : Int) + 1)) ” &&
  “ (((0 : Int) + 1) <= ((2 * m) + 2)) ” &&
  “ (prim_heap_loop_state g (0 : Int) (0 : Int) s ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) ((@repeat_Z Int) ((0 : Int)) (n)) ((@repeat_Z Int) ((-1)) (n)) (partial_map_add (partial_map_empty) ((0 : Int)) ((0 : Int))) X) ” &&
  “ (((0 : Int) < n) -> (((0 : Int) + 1) > (0 : Int))) ”
  &&  emp
  subst src
  have hlen (x : Int) : Zlength (repeat_Z x n) = n := by
    simp only [repeat_Z,Zlength,List.length_replicate,Int.ofNat_eq_coe,Int.toNat_of_nonneg (show 0 ≤ n by omega)]
  have hinit : prim_heap_loop_state g 0 0 (initSt g 0)
      (replace_Znth 0 0 (repeat_Z 1000000000 n)) (repeat_Z 0 n) (repeat_Z (-1) n)
      (partial_map_add partial_map_empty 0 0) X := by
    left
    refine ⟨rfl,rfl,?_,?_,?_,rfl,PreH20⟩
    · rw [Zlength_replace_Znth,hlen]
      rfl
    · rw [hlen]; rfl
    · rw [hlen]; rfl
  Exists (partial_map_add partial_map_empty 0 0) (initSt g 0)
  entailer!


theorem proof_of_prim_forward_star_heap_entail_wit_16 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_16 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_16
  right
  intro lf lt lw g src X n m queue_map_empty queue_map l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent s heap_capacity_2 chosen heap_size first visited heap_pos heap_vertex heap_cost popped key_out_v data_out_v PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26
  change (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 (partial_map_remove (queue_map) ((item_data (popped)))) (heap_size - 1))
  ** (naive_C_Rules.IntArray.full first n l_first)
  ** (naive_C_Rules.IntArray.full visited n l_visited)
|--
  EX l_first_2 : (List Int), EX l_visited_2 : (List Int), EX queue_map_before : partial_map, EX queue_map_2 : partial_map, EX s_2 : St,
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ ((0 : Int) <= chosen) ” &&
  “ (chosen < n) ” &&
  “ ((0 : Int) <= (heap_size - 1)) ” &&
  “ ((heap_size - 1) < heap_capacity_2) ” &&
  “ ((0 : Int) <= data_out_v) ” &&
  “ (data_out_v < n) ” &&
  “ (INT_MIN <= key_out_v) ” &&
  “ (key_out_v <= INT_MAX) ” &&
  “ (prim_heap_loop_state g src chosen s_2 l_lowcost l_visited_2 l_edge_parent queue_map_before X) ” &&
  “ (prim_queue_map_pop queue_map_before queue_map_2 data_out_v key_out_v) ” &&
  “ (prim_heap_after_pop_state g src chosen s_2 l_lowcost l_visited_2 l_edge_parent queue_map_before queue_map_2 data_out_v key_out_v X) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new l_to_new l_weight_new) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new l_first_2 l_link) ”
  &&  (naive_C_Rules.IntArray.missing_i first data_out_v (0 : Int) n l_first_2)
  ** (((first + (data_out_v * sizeof(INT)))) # Int |-> (((@Znth Int) (data_out_v) (l_first_2) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.missing_i visited data_out_v (0 : Int) n l_visited_2)
  ** (((visited + (data_out_v * sizeof(INT)))) # Int |-> (((@Znth Int) (data_out_v) (l_visited_2) ((0 : Int)))))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_2 (heap_size - 1))
  subst key_out_v
  subst data_out_v
  have hmin : partial_map_minimum queue_map (heap_item (item_key popped) (item_data popped)) := PreH3
  have h := prim_heap_loop_pop_after PreH21 PreH20 PreH22.prim_src_valid ⟨PreH14,PreH4⟩ PreH25 hmin
  Exists l_first l_visited queue_map (partial_map_remove queue_map (item_data popped)) s
  sep_apply (naive_C_Rules.IntArray.full_split_to_missing_i first (item_data popped) n l_first 0 (by omega))
  sep_apply (naive_C_Rules.IntArray.full_split_to_missing_i visited (item_data popped) n l_visited 0 (by omega))
  entailer!


theorem proof_of_prim_forward_star_heap_entail_wit_17 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_17 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_17
  left
  intro lf lt lw g src X from_arr to_arr weight_arr n m queue_map_empty queue_map l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent queue_map_before queue_map_2 s heap_capacity_2 chosen heap_size minIndex min out_u out_v out_wt from_new to_new weight_new first link lowcost visited edge_parent heap_pos heap_vertex heap_cost PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26
  change ((( &( "minIndex" ) )) # Int |-> (minIndex))
  ** (naive_C_Rules.IntArray.full from_arr m lf)
  ** (naive_C_Rules.IntArray.full to_arr m lt)
  ** (naive_C_Rules.IntArray.full weight_arr m lw)
  ** (naive_C_Rules.IntArray.undef_full out_u (n - 1))
  ** (naive_C_Rules.IntArray.undef_full out_v (n - 1))
  ** (naive_C_Rules.IntArray.undef_full out_wt (n - 1))
  ** (naive_C_Rules.IntArray.full from_new (2 * m) l_from_new)
  ** (naive_C_Rules.IntArray.full to_new (2 * m) l_to_new)
  ** (naive_C_Rules.IntArray.full weight_new (2 * m) l_weight_new)
  ** (naive_C_Rules.IntArray.missing_i first minIndex (0 : Int) n l_first)
  ** (((first + (minIndex * sizeof(INT)))) # Int |-> (((@Znth Int) (minIndex) (l_first) ((0 : Int)))))
  ** (naive_C_Rules.IntArray.full link (2 * m) l_link)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
  ** (naive_C_Rules.IntArray.missing_i visited minIndex (0 : Int) n l_visited)
  ** (((visited + (minIndex * sizeof(INT)))) # Int |-> (1))
  ** (naive_C_Rules.IntArray.full edge_parent n l_edge_parent)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_2 heap_size)
|--
  EX selected : Int, EX l_first_2 : (List Int), EX l_link_2 : (List Int), EX l_from_new_2 : (List Int), EX l_to_new_2 : (List Int), EX l_weight_new_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_visited_2 : (List Int), EX l_edge_parent_2 : (List Int), EX l_lowcost_cur : (List Int), EX l_edge_parent_cur : (List Int), EX queue_map_before_2 : partial_map, EX queue_map_cur : partial_map, EX s_2 : St, EX s_after : St,
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ (1 <= (chosen + 1)) ” &&
  “ ((chosen + 1) <= n) ” &&
  “ ((0 : Int) <= heap_size) ” &&
  “ (heap_size <= heap_capacity_2) ” &&
  “ ((0 : Int) <= selected) ” &&
  “ (selected < n) ” &&
  “ (prim_heap_scan_state g src (chosen + 1) s_2 s_after l_from_new_2 l_first_2 l_link_2 l_to_new_2 l_weight_new_2 l_lowcost_2 ((@replace_Znth Int) (selected) (1) (l_visited_2)) l_edge_parent_2 l_lowcost_cur l_edge_parent_cur ((@Znth Int) (minIndex) (l_first) ((0 : Int))) selected min queue_map_before_2 l_lowcost_cur l_edge_parent_cur queue_map_cur X) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new_2 l_first_2 l_link_2) ”
  &&  (naive_C_Rules.IntArray.full from_arr m lf)
  ** (naive_C_Rules.IntArray.full to_arr m lt)
  ** (naive_C_Rules.IntArray.full weight_arr m lw)
  ** (naive_C_Rules.IntArray.undef_full out_u (n - 1))
  ** (naive_C_Rules.IntArray.undef_full out_v (n - 1))
  ** (naive_C_Rules.IntArray.undef_full out_wt (n - 1))
  ** (naive_C_Rules.IntArray.full from_new (2 * m) l_from_new_2)
  ** (naive_C_Rules.IntArray.full to_new (2 * m) l_to_new_2)
  ** (naive_C_Rules.IntArray.full weight_new (2 * m) l_weight_new_2)
  ** (naive_C_Rules.IntArray.full first n l_first_2)
  ** (naive_C_Rules.IntArray.full link (2 * m) l_link_2)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_cur)
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited_2)))
  ** (naive_C_Rules.IntArray.full edge_parent n l_edge_parent_cur)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)
  ** ((( &( "minIndex" ) )) # Int |->_)
  have hmerge_first : ((first + minIndex * sizeof(INT)) # Int |-> (Znth minIndex l_first 0)) **
      naive_C_Rules.IntArray.missing_i first minIndex 0 n l_first |--
      naive_C_Rules.IntArray.full first n (replace_Znth minIndex (Znth minIndex l_first 0) l_first) :=
    naive_C_Rules.IntArray.missing_i_merge_to_full first minIndex n (Znth minIndex l_first 0) l_first ⟨PreH13,PreH14⟩
  sep_apply hmerge_first
  simp only [replace_Znth_Znth]
  have hmerge_visited : ((visited + minIndex * sizeof(INT)) # Int |-> 1) **
      naive_C_Rules.IntArray.missing_i visited minIndex 0 n l_visited |--
      naive_C_Rules.IntArray.full visited n (replace_Znth minIndex 1 l_visited) :=
    naive_C_Rules.IntArray.missing_i_merge_to_full visited minIndex n 1 l_visited ⟨PreH13,PreH14⟩
  sep_apply hmerge_visited
  sep_apply (keep_array_length lowcost n l_lowcost)
  sep_apply (keep_array_length visited n (replace_Znth minIndex 1 l_visited))
  sep_apply (keep_array_length edge_parent n l_edge_parent)
  pureIntros
  have hlc : Zlength l_lowcost = n := by assumption
  have hv : Zlength (replace_Znth minIndex 1 l_visited) = n := by assumption
  rw [Zlength_replace_Znth] at hv
  have hep : Zlength l_edge_parent = n := by assumption
  obtain ⟨sn,hscan⟩ := prim_heap_after_pop_scan_start PreH23 PreH24 PreH25 PreH26 hlc hv hep
    ⟨PreH9,PreH10⟩ ⟨PreH13,PreH14⟩ PreH19
  Exists minIndex l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent
    l_lowcost l_edge_parent queue_map_2 queue_map_2 s sn
  have hforget : (( &( "minIndex" ) ) # Int |-> minIndex) |-- (( &( "minIndex" ) ) # Int |->_) :=
    naive_C_Rules.store_int_undef_store_int _ _
  sep_apply hforget
  entailer!


theorem proof_of_prim_forward_star_heap_entail_wit_18 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_18 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_18
  left
  intro lf lt lw g src X from_arr to_arr weight_arr n m queue_map_empty queue_map queue_map_cur current_edge selected l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost_cur l_edge_parent_cur queue_map_before s s_after heap_capacity_2 chosen heap_size min out_u out_v out_wt from_new to_new weight_new first link lowcost visited edge_parent heap_pos heap_vertex heap_cost n_after PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30
  change (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 (partial_map_update_or_add (queue_map_cur) ((Znth current_edge l_to_new (0 : Int))) ((Znth current_edge l_weight_new (0 : Int)))) n_after)
  ** (naive_C_Rules.IntArray.full edge_parent n ((@replace_Znth Int) ((Znth current_edge l_to_new (0 : Int))) (current_edge) (l_edge_parent_cur)))
  ** (naive_C_Rules.IntArray.full lowcost n ((@replace_Znth Int) ((Znth current_edge l_to_new (0 : Int))) ((Znth current_edge l_weight_new (0 : Int))) (l_lowcost_cur)))
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** (naive_C_Rules.IntArray.full weight_new (2 * m) l_weight_new)
  ** (naive_C_Rules.IntArray.full to_new (2 * m) l_to_new)
  ** (naive_C_Rules.IntArray.full from_arr m lf)
  ** (naive_C_Rules.IntArray.full to_arr m lt)
  ** (naive_C_Rules.IntArray.full weight_arr m lw)
  ** (naive_C_Rules.IntArray.undef_full out_u (n - 1))
  ** (naive_C_Rules.IntArray.undef_full out_v (n - 1))
  ** (naive_C_Rules.IntArray.undef_full out_wt (n - 1))
  ** (naive_C_Rules.IntArray.full from_new (2 * m) l_from_new)
  ** (naive_C_Rules.IntArray.full first n l_first)
  ** (naive_C_Rules.IntArray.full link (2 * m) l_link)
|--
  EX current_edge_2 : Int, EX selected_2 : Int, EX l_first_2 : (List Int), EX l_link_2 : (List Int), EX l_from_new_2 : (List Int), EX l_to_new_2 : (List Int), EX l_weight_new_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_visited_2 : (List Int), EX l_edge_parent_2 : (List Int), EX l_lowcost_cur_2 : (List Int), EX l_lowcost_next : (List Int), EX l_edge_parent_next : (List Int), EX queue_map_before_2 : partial_map, EX queue_map_cur_2 : partial_map, EX queue_map_next : partial_map, EX s_2 : St, EX s_after_2 : St,
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ ((0 : Int) <= n_after) ” &&
  “ (n_after <= heap_capacity_2) ” &&
  “ (1 <= chosen) ” &&
  “ (chosen <= n) ” &&
  “ ((0 : Int) <= selected_2) ” &&
  “ (selected_2 < n) ” &&
  “ ((0 : Int) <= current_edge) ” &&
  “ (current_edge < (2 * m)) ” &&
  “ ((0 : Int) <= (Znth current_edge l_to_new (0 : Int))) ” &&
  “ ((Znth current_edge l_to_new (0 : Int)) < n) ” &&
  “ (INT_MIN <= (Znth current_edge l_weight_new (0 : Int))) ” &&
  “ ((Znth current_edge l_weight_new (0 : Int)) <= INT_MAX) ” &&
  “ ((Znth current_edge l_weight_new (0 : Int)) < ((@Znth Int) ((Znth current_edge l_to_new (0 : Int))) (l_lowcost_cur_2) ((0 : Int)))) ” &&
  “ (((@Znth Int) ((Znth current_edge l_to_new (0 : Int))) (((@replace_Znth Int) (selected_2) (1) (l_visited_2))) ((0 : Int))) = (0 : Int)) ” &&
  “ (current_edge_2 = ((@Znth Int) (current_edge) (l_link_2) ((0 : Int)))) ” &&
  “ ((Znth current_edge l_to_new (0 : Int)) = ((@Znth Int) (current_edge) (l_to_new_2) ((0 : Int)))) ” &&
  “ ((Znth current_edge l_weight_new (0 : Int)) = ((@Znth Int) (current_edge) (l_weight_new_2) ((0 : Int)))) ” &&
  “ (queue_map_next = (partial_map_update_or_add (queue_map_cur_2) ((Znth current_edge l_to_new (0 : Int))) ((Znth current_edge l_weight_new (0 : Int))))) ” &&
  “ (prim_heap_scan_state g src chosen s_2 s_after_2 l_from_new_2 l_first_2 l_link_2 l_to_new_2 l_weight_new_2 l_lowcost_2 ((@replace_Znth Int) (selected_2) (1) (l_visited_2)) l_edge_parent_2 l_lowcost_next l_edge_parent_next current_edge_2 selected_2 min queue_map_before_2 l_lowcost_next l_edge_parent_next queue_map_next X) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new_2 l_first_2 l_link_2) ”
  &&  (naive_C_Rules.IntArray.full from_arr m lf)
  ** (naive_C_Rules.IntArray.full to_arr m lt)
  ** (naive_C_Rules.IntArray.full weight_arr m lw)
  ** (naive_C_Rules.IntArray.undef_full out_u (n - 1))
  ** (naive_C_Rules.IntArray.undef_full out_v (n - 1))
  ** (naive_C_Rules.IntArray.undef_full out_wt (n - 1))
  ** (naive_C_Rules.IntArray.full from_new (2 * m) l_from_new_2)
  ** (naive_C_Rules.IntArray.full to_new (2 * m) l_to_new_2)
  ** (naive_C_Rules.IntArray.full weight_new (2 * m) l_weight_new_2)
  ** (naive_C_Rules.IntArray.full first n l_first_2)
  ** (naive_C_Rules.IntArray.full link (2 * m) l_link_2)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_next)
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (selected_2) (1) (l_visited_2)))
  ** (naive_C_Rules.IntArray.full edge_parent n l_edge_parent_next)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_next n_after)
  sep_apply (keep_heap_bound heap_cost heap_vertex heap_pos n heap_capacity_2 n_after
    (partial_map_update_or_add queue_map_cur (Znth current_edge l_to_new 0) (Znth current_edge l_weight_new 0)))
  sep_apply (keep_array_length visited n (replace_Znth selected 1 l_visited))
  pureIntros
  have hlen : Zlength (replace_Znth selected 1 l_visited) = n := by assumption
  rw [Zlength_replace_Znth] at hlen
  have hn := connected_array_graph_vertex_count_le_twice_edges PreH27 PreH28.prim_connected PreH9
  have hnonneg : 0 ≤ n_after := by
    rcases PreH1 with ⟨_,he⟩ | ⟨_,he⟩ <;> omega
  have hidx : vvalid s_after.graph_in_state selected := by
    apply (PreH23.2.2.1 selected (array_graph_vertex_in PreH27 ⟨PreH21,PreH22⟩)).mp
    rw [Znth_replace_Znth_Same 0 l_visited selected 1 (by rw [hlen]; exact ⟨PreH21,PreH22⟩)]
    omega
  have hc := scan_map_prefix_cut_of_unvisited PreH27 PreH28.prim_graph_valid PreH29 PreH23.2.2.1
    hidx PreH23.2.2.2.2.2.1 PreH8 PreH3
  have hs := prim_heap_scan_state_step PreH27 PreH29 PreH24 PreH25 PreH26 PreH8 PreH23
    (Or.inl ⟨hc,PreH2,rfl,rfl⟩) (Or.inl ⟨hc,PreH2,rfl⟩)
  have hw := directed_array_graph_weight_range PreH27 PreH29 PreH26 ⟨PreH7,PreH6⟩
  Exists (Znth current_edge l_link 0) selected l_first l_link l_from_new l_to_new l_weight_new
    l_lowcost l_visited l_edge_parent l_lowcost_cur
    (replace_Znth (Znth current_edge l_to_new 0) (Znth current_edge l_weight_new 0) l_lowcost_cur)
    (replace_Znth (Znth current_edge l_to_new 0) current_edge l_edge_parent_cur)
    queue_map_before queue_map_cur
    (partial_map_update_or_add queue_map_cur (Znth current_edge l_to_new 0) (Znth current_edge l_weight_new 0)) s s_after
  entailer!


theorem proof_of_prim_forward_star_heap_entail_wit_19_1 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_19_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_19_1
  right
  intro lf lt lw g src X n m queue_map_empty queue_map queue_map_cur current_edge selected l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost_cur l_lowcost_next l_edge_parent_next queue_map_before queue_map_cur_2 queue_map_next s s_after heap_capacity_2 heap_size chosen cur_edge to_node edge_weight min PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34
  change TT && emp 
|--
  EX l_lowcost_2 : (List Int), EX l_edge_parent_2 : (List Int), EX queue_map_before_2 : partial_map, EX queue_map_cur_3 : partial_map, EX s_2 : St, EX s_after_2 : St,
  “ (prim_heap_scan_state g (0 : Int) chosen s_2 s_after_2 l_from_new l_first l_link l_to_new l_weight_new l_lowcost_2 ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent_2 l_lowcost_next l_edge_parent_next (Znth cur_edge l_link (0 : Int)) selected min queue_map_before_2 l_lowcost_next l_edge_parent_next (partial_map_update_or_add (queue_map_cur_2) (to_node) (edge_weight)) X) ”
  &&  emp
  subst src
  rw [PreH23,PreH26] at PreH27
  Exists l_lowcost l_edge_parent queue_map_before queue_map_next s s_after
  entailer!


theorem proof_of_prim_forward_star_heap_entail_wit_19_2 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_19_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_19_2
  right
  intro lf lt lw g src X n m queue_map_empty queue_map current_edge selected l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost_cur l_edge_parent_cur queue_map_before queue_map_cur s s_after heap_capacity_2 chosen heap_size min PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28
  change TT && emp 
|--
  EX l_lowcost_2 : (List Int), EX l_edge_parent_2 : (List Int), EX queue_map_before_2 : partial_map, EX queue_map_cur_2 : partial_map, EX s_2 : St, EX s_after_2 : St,
  “ (prim_heap_scan_state g (0 : Int) chosen s_2 s_after_2 l_from_new l_first l_link l_to_new l_weight_new l_lowcost_2 ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent_2 l_lowcost_cur l_edge_parent_cur (Znth current_edge l_link (0 : Int)) selected min queue_map_before_2 l_lowcost_cur l_edge_parent_cur queue_map_cur X) ”
  &&  emp
  have hno := scan_map_prefix_not_cut_of_visited PreH25 PreH26.prim_graph_valid PreH27
    PreH21.2.2.1 PreH21.2.2.2.2.2.1 PreH6 PreH1
  have hs := prim_heap_scan_state_step PreH25 PreH27 PreH22 PreH23 PreH24 PreH6 PreH21
    (Or.inr ⟨Or.inl hno,rfl,rfl⟩) (Or.inr ⟨Or.inl hno,rfl⟩)
  rw [PreH13] at hs
  Exists l_lowcost l_edge_parent queue_map_before queue_map_cur s s_after
  entailer!


theorem proof_of_prim_forward_star_heap_entail_wit_19_3 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_19_3 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_19_3
  right
  intro lf lt lw g src X n m queue_map_empty queue_map current_edge selected l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost_cur l_edge_parent_cur queue_map_before queue_map_cur s s_after heap_capacity_2 chosen heap_size min PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26
  change TT && emp 
|--
  EX l_lowcost_2 : (List Int), EX l_edge_parent_2 : (List Int), EX queue_map_before_2 : partial_map, EX queue_map_cur_2 : partial_map, EX s_2 : St, EX s_after_2 : St,
  “ (prim_heap_scan_state g (0 : Int) chosen s_2 s_after_2 l_from_new l_first l_link l_to_new l_weight_new l_lowcost_2 ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent_2 l_lowcost_cur l_edge_parent_cur (Znth current_edge l_link (0 : Int)) selected min queue_map_before_2 l_lowcost_cur l_edge_parent_cur queue_map_cur X) ”
  &&  emp
  have hb := directed_array_graph_to_range PreH23 PreH25 PreH20 PreH21 ⟨PreH3,PreH2⟩
  exfalso
  omega


theorem proof_of_prim_forward_star_heap_entail_wit_19_4 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_19_4 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_19_4
  right
  intro lf lt lw g src X n m queue_map_empty queue_map current_edge selected l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost_cur l_edge_parent_cur queue_map_before queue_map_cur s s_after heap_capacity_2 chosen heap_size min PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27
  change TT && emp 
|--
  EX l_lowcost_2 : (List Int), EX l_edge_parent_2 : (List Int), EX queue_map_before_2 : partial_map, EX queue_map_cur_2 : partial_map, EX s_2 : St, EX s_after_2 : St,
  “ (prim_heap_scan_state g (0 : Int) chosen s_2 s_after_2 l_from_new l_first l_link l_to_new l_weight_new l_lowcost_2 ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent_2 l_lowcost_cur l_edge_parent_cur (Znth current_edge l_link (0 : Int)) selected min queue_map_before_2 l_lowcost_cur l_edge_parent_cur queue_map_cur X) ”
  &&  emp
  have hb := directed_array_graph_to_range PreH24 PreH26 PreH21 PreH22 ⟨PreH4,PreH3⟩
  exfalso
  omega


theorem proof_of_prim_forward_star_heap_entail_wit_19_5 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_19_5 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_19_5
  right
  intro lf lt lw g src X n m queue_map_empty queue_map current_edge selected l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost_cur l_edge_parent_cur queue_map_before queue_map_cur s s_after heap_capacity_2 chosen heap_size min PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29
  change TT && emp 
|--
  EX l_lowcost_2 : (List Int), EX l_edge_parent_2 : (List Int), EX queue_map_before_2 : partial_map, EX queue_map_cur_2 : partial_map, EX s_2 : St, EX s_after_2 : St,
  “ (prim_heap_scan_state g (0 : Int) chosen s_2 s_after_2 l_from_new l_first l_link l_to_new l_weight_new l_lowcost_2 ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent_2 l_lowcost_cur l_edge_parent_cur (Znth current_edge l_link (0 : Int)) selected min queue_map_before_2 l_lowcost_cur l_edge_parent_cur queue_map_cur X) ”
  &&  emp
  have hs := prim_heap_scan_state_step PreH26 PreH28 PreH23 PreH24 PreH25 PreH7 PreH22
    (Or.inr ⟨Or.inr PreH1,rfl,rfl⟩) (Or.inr ⟨Or.inr PreH1,rfl⟩)
  rw [PreH14] at hs
  Exists l_lowcost l_edge_parent queue_map_before queue_map_cur s s_after
  entailer!


theorem proof_of_prim_forward_star_heap_entail_wit_19_6 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_19_6 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_19_6
  right
  intro lf lt lw g src X n m queue_map_empty queue_map current_edge selected l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost_cur l_edge_parent_cur queue_map_before queue_map_cur s s_after heap_capacity_2 chosen heap_size min PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24
  change TT && emp 
|--
  EX l_lowcost_2 : (List Int), EX l_edge_parent_2 : (List Int), EX queue_map_before_2 : partial_map, EX queue_map_cur_2 : partial_map, EX s_2 : St, EX s_after_2 : St,
  “ (prim_heap_scan_state g (0 : Int) chosen s_2 s_after_2 l_from_new l_first l_link l_to_new l_weight_new l_lowcost_2 ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent_2 l_lowcost_cur l_edge_parent_cur (-1) selected min queue_map_before_2 l_lowcost_cur l_edge_parent_cur queue_map_cur X) ”
  &&  emp
  have hb := ((vertex_directed_edges_In g l_from_new selected current_edge).mp
    (scan_minIndex_adjacency_prefix_current_in PreH2
      (scan_minIndex_adjacency_map_prefix_to_scan PreH17.2.2.2.2.2.1))).1
  rw [array_graph_edge_count PreH21] at hb
  exfalso
  omega


theorem proof_of_prim_forward_star_heap_entail_wit_19_7 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_19_7 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_19_7
  right
  intro lf lt lw g src X n m queue_map_empty queue_map current_edge selected l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost_cur l_edge_parent_cur queue_map_before queue_map_cur s s_after heap_capacity_2 chosen heap_size min PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25
  change TT && emp 
|--
  EX l_lowcost_2 : (List Int), EX l_edge_parent_2 : (List Int), EX queue_map_before_2 : partial_map, EX queue_map_cur_2 : partial_map, EX s_2 : St, EX s_after_2 : St,
  “ (prim_heap_scan_state g (0 : Int) chosen s_2 s_after_2 l_from_new l_first l_link l_to_new l_weight_new l_lowcost_2 ((@replace_Znth Int) (selected) (1) (l_visited)) l_edge_parent_2 l_lowcost_cur l_edge_parent_cur (-1) selected min queue_map_before_2 l_lowcost_cur l_edge_parent_cur queue_map_cur X) ”
  &&  emp
  have hb := ((vertex_directed_edges_In g l_from_new selected current_edge).mp
    (scan_minIndex_adjacency_prefix_current_in PreH3
      (scan_minIndex_adjacency_map_prefix_to_scan PreH18.2.2.2.2.2.1))).1
  rw [array_graph_edge_count PreH22] at hb
  exfalso
  omega


theorem proof_of_prim_forward_star_heap_entail_wit_20 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_20 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_20
  left
  intro lf lt lw g src X from_arr to_arr weight_arr n m queue_map_empty queue_map current_edge selected l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost_cur l_edge_parent_cur queue_map_before queue_map_cur s s_after heap_capacity_2 chosen heap_size min out_u out_v out_wt from_new to_new weight_new first link lowcost visited edge_parent heap_pos heap_vertex heap_cost PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23
  change (naive_C_Rules.IntArray.full from_arr m lf)
  ** (naive_C_Rules.IntArray.full to_arr m lt)
  ** (naive_C_Rules.IntArray.full weight_arr m lw)
  ** (naive_C_Rules.IntArray.undef_full out_u (n - 1))
  ** (naive_C_Rules.IntArray.undef_full out_v (n - 1))
  ** (naive_C_Rules.IntArray.undef_full out_wt (n - 1))
  ** (naive_C_Rules.IntArray.full from_new (2 * m) l_from_new)
  ** (naive_C_Rules.IntArray.full to_new (2 * m) l_to_new)
  ** (naive_C_Rules.IntArray.full weight_new (2 * m) l_weight_new)
  ** (naive_C_Rules.IntArray.full first n l_first)
  ** (naive_C_Rules.IntArray.full link (2 * m) l_link)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_cur)
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** (naive_C_Rules.IntArray.full edge_parent n l_edge_parent_cur)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)
|--
  EX l_first_2 : (List Int), EX l_link_2 : (List Int), EX l_from_new_2 : (List Int), EX l_to_new_2 : (List Int), EX l_weight_new_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_visited_2 : (List Int), EX l_edge_parent_2 : (List Int), EX queue_map_2 : partial_map, EX s_2 : St,
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ ((0 : Int) <= chosen) ” &&
  “ (chosen <= n) ” &&
  “ ((0 : Int) <= heap_size) ” &&
  “ (heap_size <= heap_capacity_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new_2 l_first_2 l_link_2) ” &&
  “ (prim_heap_loop_state g src chosen s_2 l_lowcost_2 l_visited_2 l_edge_parent_2 queue_map_2 X) ” &&
  “ ((chosen < n) -> (heap_size > (0 : Int))) ”
  &&  (naive_C_Rules.IntArray.full from_arr m lf)
  ** (naive_C_Rules.IntArray.full to_arr m lt)
  ** (naive_C_Rules.IntArray.full weight_arr m lw)
  ** (naive_C_Rules.IntArray.undef_full out_u (n - 1))
  ** (naive_C_Rules.IntArray.undef_full out_v (n - 1))
  ** (naive_C_Rules.IntArray.undef_full out_wt (n - 1))
  ** (naive_C_Rules.IntArray.full from_new (2 * m) l_from_new_2)
  ** (naive_C_Rules.IntArray.full to_new (2 * m) l_to_new_2)
  ** (naive_C_Rules.IntArray.full weight_new (2 * m) l_weight_new_2)
  ** (naive_C_Rules.IntArray.full first n l_first_2)
  ** (naive_C_Rules.IntArray.full link (2 * m) l_link_2)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
  ** (naive_C_Rules.IntArray.full visited n l_visited_2)
  ** (naive_C_Rules.IntArray.full edge_parent n l_edge_parent_2)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_2 heap_size)
  rw [PreH1] at PreH16
  have hloop := prim_heap_scan_state_finish_loop PreH20 PreH22 PreH17 PreH18 PreH16
  by_cases hlt : chosen < n
  · obtain ⟨v,k,hpresent⟩ := prim_heap_loop_state_present_if_unfinished PreH20 PreH21 hlt hloop
    sep_apply (keep_heap_positive heap_cost heap_vertex heap_pos n heap_capacity_2 heap_size v k queue_map_cur hpresent)
    pureIntros
    Exists l_first l_link l_from_new l_to_new l_weight_new l_lowcost_cur
      (replace_Znth selected 1 l_visited) l_edge_parent_cur queue_map_cur s_after
    entailer!
  · Exists l_first l_link l_from_new l_to_new l_weight_new l_lowcost_cur
      (replace_Znth selected 1 l_visited) l_edge_parent_cur queue_map_cur s_after
    entailer!


theorem proof_of_prim_forward_star_heap_entail_wit_21_1 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_21_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_21_1
  left
  intro lf lt lw g src X from_arr to_arr weight_arr n m queue_map_empty l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent queue_map s heap_capacity_2 chosen heap_size out_u out_v out_wt from_new to_new weight_new first link lowcost visited edge_parent heap_pos heap_vertex heap_cost PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22
  change ((( &( "chosen" ) )) # Int |-> (chosen))
  ** (naive_C_Rules.IntArray.full from_arr m lf)
  ** (naive_C_Rules.IntArray.full to_arr m lt)
  ** (naive_C_Rules.IntArray.full weight_arr m lw)
  ** (naive_C_Rules.IntArray.undef_full out_u (n - 1))
  ** (naive_C_Rules.IntArray.undef_full out_v (n - 1))
  ** (naive_C_Rules.IntArray.undef_full out_wt (n - 1))
  ** (naive_C_Rules.IntArray.full from_new (2 * m) l_from_new)
  ** (naive_C_Rules.IntArray.full to_new (2 * m) l_to_new)
  ** (naive_C_Rules.IntArray.full weight_new (2 * m) l_weight_new)
  ** (naive_C_Rules.IntArray.full first n l_first)
  ** (naive_C_Rules.IntArray.full link (2 * m) l_link)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
  ** (naive_C_Rules.IntArray.full visited n l_visited)
  ** (naive_C_Rules.IntArray.full edge_parent n l_edge_parent)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size)
|--
  EX l_first_2 : (List Int), EX l_link_2 : (List Int), EX l_from_new_2 : (List Int), EX l_to_new_2 : (List Int), EX l_weight_new_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_visited_2 : (List Int), EX l_edge_parent_2 : (List Int), EX l_out_u : (List Int), EX l_out_v : (List Int), EX l_out_wt : (List Int), EX queue_map_2 : partial_map, EX s_2 : St, EX rg : G,
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= n) ” &&
  “ ((0 : Int) <= (n - 1)) ” &&
  “ ((0 : Int) = (1 - 1)) ” &&
  “ forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lf) ((0 : Int)))) ∧ (((@Znth Int) (a) (lf) ((0 : Int))) < n))) ” &&
  “ forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lt) ((0 : Int)))) ∧ (((@Znth Int) (a) (lt) ((0 : Int))) < n))) ” &&
  “ forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lw) ((0 : Int)))) ∧ (((@Znth Int) (a) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new_2 l_first_2 l_link_2) ” &&
  “ (prim_heap_done_state g src s_2 l_lowcost_2 l_visited_2 l_edge_parent_2 queue_map_2 X) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited_2) ” &&
  “ ((state_vertex_count (s_2)) = n) ” &&
  “ (selected_edges_match_state g src s_2 l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost_2 l_edge_parent_2 1000000000) ” &&
  “ (prim_state_graph_matches rg s_2) ” &&
  “ (prim_result_graph_matches_array_prefix n (0 : Int) l_out_u l_out_v l_out_wt g rg l_edge_parent_2 l_from_new_2 l_to_new_2 l_weight_new_2) ” &&
  “ forall (v : Int), (((1 <= v) ∧ (v < n)) -> (((0 : Int) <= ((@Znth Int) (v) (l_edge_parent_2) ((0 : Int)))) ∧ (((@Znth Int) (v) (l_edge_parent_2) ((0 : Int))) < (2 * m)))) ” &&
  “ ((1 < n) -> (((0 : Int) <= ((@Znth Int) (1) (l_edge_parent_2) ((0 : Int)))) ∧ (((@Znth Int) (1) (l_edge_parent_2) ((0 : Int))) < (2 * m)))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  ((( &( "chosen" ) )) # Int |-> (n))
  ** (naive_C_Rules.IntArray.full from_arr m lf)
  ** (naive_C_Rules.IntArray.full to_arr m lt)
  ** (naive_C_Rules.IntArray.full weight_arr m lw)
  ** (naive_C_Rules.IntArray.seg out_u (0 : Int) (0 : Int) l_out_u)
  ** (naive_C_Rules.IntArray.undef_seg out_u (0 : Int) (n - 1))
  ** (naive_C_Rules.IntArray.seg out_v (0 : Int) (0 : Int) l_out_v)
  ** (naive_C_Rules.IntArray.undef_seg out_v (0 : Int) (n - 1))
  ** (naive_C_Rules.IntArray.seg out_wt (0 : Int) (0 : Int) l_out_wt)
  ** (naive_C_Rules.IntArray.undef_seg out_wt (0 : Int) (n - 1))
  ** (naive_C_Rules.IntArray.full from_new (2 * m) l_from_new_2)
  ** (naive_C_Rules.IntArray.full to_new (2 * m) l_to_new_2)
  ** (naive_C_Rules.IntArray.full weight_new (2 * m) l_weight_new_2)
  ** (naive_C_Rules.IntArray.full first n l_first_2)
  ** (naive_C_Rules.IntArray.full link (2 * m) l_link_2)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
  ** (naive_C_Rules.IntArray.full visited n l_visited_2)
  ** (naive_C_Rules.IntArray.full edge_parent n l_edge_parent_2)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_2 heap_size)
  have hi : chosen = n := by omega
  subst chosen
  sep_apply (keep_array_length lowcost n l_lowcost)
  pureIntros
  have hlen : Zlength l_lowcost = n := by assumption
  have hd := prim_heap_loop_state_done PreH17 PreH18.prim_graph_valid (by omega) hlen PreH21
  have hgrow := hd.1
  have hvisit := hd.2.1
  have hcount : state_vertex_count s = n := hd.2.2.1.trans hlen
  have hparent := hd.2.2.2.1
  have hlow := hd.2.2.2.2.1
  have hsafe := hd.2.2.2.2.2.2
  rw [PreH8] at hd hparent
  have hbounds := parent_edges_match_state_all_range PreH17 hgrow hcount hparent
  have hpre := result_prefix_empty n g s.graph_in_state l_edge_parent l_from_new l_to_new l_weight_new (by omega)
  have hmatch : prim_state_graph_matches s.graph_in_state s := rfl
  Exists l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent
    ([] : List Int) ([] : List Int) ([] : List Int) queue_map s s.graph_in_state
  entailer!

  sep_apply (naive_C_Rules.IntArray.undef_full_to_undef_seg out_u (n-1))
  sep_apply (naive_C_Rules.IntArray.undef_full_to_undef_seg out_v (n-1))
  sep_apply (naive_C_Rules.IntArray.undef_full_to_undef_seg out_wt (n-1))
  sep_apply_right (naive_C_Rules.IntArray.seg_empty out_u 0 0).2
  sep_apply_right (naive_C_Rules.IntArray.seg_empty out_v 0 0).2
  sep_apply_right (naive_C_Rules.IntArray.seg_empty out_wt 0 0).2
  entailer!

theorem proof_of_prim_forward_star_heap_entail_wit_21_2 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_21_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_21_2
  left
  intro lf lt lw g src X from_arr to_arr weight_arr n m queue_map_empty l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent queue_map s heap_capacity_2 chosen heap_size out_u out_v out_wt from_new to_new weight_new first link lowcost visited edge_parent heap_pos heap_vertex heap_cost PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23
  change ((( &( "chosen" ) )) # Int |-> (chosen))
  ** (naive_C_Rules.IntArray.full from_arr m lf)
  ** (naive_C_Rules.IntArray.full to_arr m lt)
  ** (naive_C_Rules.IntArray.full weight_arr m lw)
  ** (naive_C_Rules.IntArray.undef_full out_u (n - 1))
  ** (naive_C_Rules.IntArray.undef_full out_v (n - 1))
  ** (naive_C_Rules.IntArray.undef_full out_wt (n - 1))
  ** (naive_C_Rules.IntArray.full from_new (2 * m) l_from_new)
  ** (naive_C_Rules.IntArray.full to_new (2 * m) l_to_new)
  ** (naive_C_Rules.IntArray.full weight_new (2 * m) l_weight_new)
  ** (naive_C_Rules.IntArray.full first n l_first)
  ** (naive_C_Rules.IntArray.full link (2 * m) l_link)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
  ** (naive_C_Rules.IntArray.full visited n l_visited)
  ** (naive_C_Rules.IntArray.full edge_parent n l_edge_parent)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size)
|--
  EX l_first_2 : (List Int), EX l_link_2 : (List Int), EX l_from_new_2 : (List Int), EX l_to_new_2 : (List Int), EX l_weight_new_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_visited_2 : (List Int), EX l_edge_parent_2 : (List Int), EX l_out_u : (List Int), EX l_out_v : (List Int), EX l_out_wt : (List Int), EX queue_map_2 : partial_map, EX s_2 : St, EX rg : G,
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ (src = (0 : Int)) ” &&
  “ (heap_capacity_2 = ((2 * m) + 2)) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= n) ” &&
  “ ((0 : Int) <= (n - 1)) ” &&
  “ ((0 : Int) = (1 - 1)) ” &&
  “ forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lf) ((0 : Int)))) ∧ (((@Znth Int) (a) (lf) ((0 : Int))) < n))) ” &&
  “ forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lt) ((0 : Int)))) ∧ (((@Znth Int) (a) (lt) ((0 : Int))) < n))) ” &&
  “ forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lw) ((0 : Int)))) ∧ (((@Znth Int) (a) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new_2 l_first_2 l_link_2) ” &&
  “ (prim_heap_done_state g src s_2 l_lowcost_2 l_visited_2 l_edge_parent_2 queue_map_2 X) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited_2) ” &&
  “ ((state_vertex_count (s_2)) = n) ” &&
  “ (selected_edges_match_state g src s_2 l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost_2 l_edge_parent_2 1000000000) ” &&
  “ (prim_state_graph_matches rg s_2) ” &&
  “ (prim_result_graph_matches_array_prefix n (0 : Int) l_out_u l_out_v l_out_wt g rg l_edge_parent_2 l_from_new_2 l_to_new_2 l_weight_new_2) ” &&
  “ forall (v : Int), (((1 <= v) ∧ (v < n)) -> (((0 : Int) <= ((@Znth Int) (v) (l_edge_parent_2) ((0 : Int)))) ∧ (((@Znth Int) (v) (l_edge_parent_2) ((0 : Int))) < (2 * m)))) ” &&
  “ ((1 < n) -> (((0 : Int) <= ((@Znth Int) (1) (l_edge_parent_2) ((0 : Int)))) ∧ (((@Znth Int) (1) (l_edge_parent_2) ((0 : Int))) < (2 * m)))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  ((( &( "chosen" ) )) # Int |-> (n))
  ** (naive_C_Rules.IntArray.full from_arr m lf)
  ** (naive_C_Rules.IntArray.full to_arr m lt)
  ** (naive_C_Rules.IntArray.full weight_arr m lw)
  ** (naive_C_Rules.IntArray.seg out_u (0 : Int) (0 : Int) l_out_u)
  ** (naive_C_Rules.IntArray.undef_seg out_u (0 : Int) (n - 1))
  ** (naive_C_Rules.IntArray.seg out_v (0 : Int) (0 : Int) l_out_v)
  ** (naive_C_Rules.IntArray.undef_seg out_v (0 : Int) (n - 1))
  ** (naive_C_Rules.IntArray.seg out_wt (0 : Int) (0 : Int) l_out_wt)
  ** (naive_C_Rules.IntArray.undef_seg out_wt (0 : Int) (n - 1))
  ** (naive_C_Rules.IntArray.full from_new (2 * m) l_from_new_2)
  ** (naive_C_Rules.IntArray.full to_new (2 * m) l_to_new_2)
  ** (naive_C_Rules.IntArray.full weight_new (2 * m) l_weight_new_2)
  ** (naive_C_Rules.IntArray.full first n l_first_2)
  ** (naive_C_Rules.IntArray.full link (2 * m) l_link_2)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost_2)
  ** (naive_C_Rules.IntArray.full visited n l_visited_2)
  ** (naive_C_Rules.IntArray.full edge_parent n l_edge_parent_2)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_2 heap_size)
  have hi : chosen = n := by omega
  subst chosen
  sep_apply (keep_array_length lowcost n l_lowcost)
  pureIntros
  have hlen : Zlength l_lowcost = n := by assumption
  have hd := prim_heap_loop_state_done PreH18 PreH19.prim_graph_valid (by omega) hlen PreH22
  have hgrow := hd.1
  have hvisit := hd.2.1
  have hcount : state_vertex_count s = n := hd.2.2.1.trans hlen
  have hparent := hd.2.2.2.1
  have hlow := hd.2.2.2.2.1
  have hsafe := hd.2.2.2.2.2.2
  rw [PreH9] at hd hparent
  have hbounds := parent_edges_match_state_all_range PreH18 hgrow hcount hparent
  have hpre := result_prefix_empty n g s.graph_in_state l_edge_parent l_from_new l_to_new l_weight_new (by omega)
  have hmatch : prim_state_graph_matches s.graph_in_state s := rfl
  Exists l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent
    ([] : List Int) ([] : List Int) ([] : List Int) queue_map s s.graph_in_state
  entailer!

  sep_apply (naive_C_Rules.IntArray.undef_full_to_undef_seg out_u (n-1))
  sep_apply (naive_C_Rules.IntArray.undef_full_to_undef_seg out_v (n-1))
  sep_apply (naive_C_Rules.IntArray.undef_full_to_undef_seg out_wt (n-1))
  sep_apply_right (naive_C_Rules.IntArray.seg_empty out_u 0 0).2
  sep_apply_right (naive_C_Rules.IntArray.seg_empty out_v 0 0).2
  sep_apply_right (naive_C_Rules.IntArray.seg_empty out_wt 0 0).2
  entailer!

theorem proof_of_prim_forward_star_heap_entail_wit_22 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_22 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_22
  right
  intro lf lt lw g src X n m queue_map_empty l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_out_u l_out_v l_out_wt queue_map s rg heap_capacity_2 out_i mst_idx PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35
  change TT && emp 
|--
  EX queue_map_2 : partial_map, EX s_2 : St, EX rg_2 : G,
  “ (((@Znth Int) ((Znth out_i l_edge_parent (0 : Int))) (l_weight_new) ((0 : Int))) = (Znth (Znth out_i l_edge_parent (0 : Int)) l_weight_new (0 : Int))) ” &&
  “ (((@Znth Int) ((Znth out_i l_edge_parent (0 : Int))) (l_to_new) ((0 : Int))) = (Znth (Znth out_i l_edge_parent (0 : Int)) l_to_new (0 : Int))) ” &&
  “ (((@Znth Int) ((Znth out_i l_edge_parent (0 : Int))) (l_from_new) ((0 : Int))) = (Znth (Znth out_i l_edge_parent (0 : Int)) l_from_new (0 : Int))) ” &&
  “ (((@Znth Int) (out_i) (l_edge_parent) ((0 : Int))) = (Znth out_i l_edge_parent (0 : Int))) ” &&
  “ ((Znth out_i l_edge_parent (0 : Int)) = ((@Znth Int) (out_i) (l_edge_parent) ((0 : Int)))) ” &&
  “ (prim_heap_done_state g (0 : Int) s l_lowcost l_visited l_edge_parent queue_map X) ” &&
  “ (selected_edges_match_state g (0 : Int) s l_edge_parent) ” &&
  “ (prim_state_graph_matches rg_2 s) ” &&
  “ (prim_result_graph_matches_array_prefix (state_vertex_count (s)) (out_i - 1) l_out_u l_out_v l_out_wt g rg_2 l_edge_parent l_from_new l_to_new l_weight_new) ”
  &&  emp
  rw [PreH12] at PreH25 PreH29
  rw [PreH17,← PreH28] at PreH32
  Exists queue_map s rg
  entailer!


theorem proof_of_prim_forward_star_heap_entail_wit_23 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_23 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_entail_wit_23
  right
  intro lf lt lw g src X n m queue_map_empty l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_out_u l_out_v l_out_wt queue_map s rg edge_id mst_idx out_i heap_capacity_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33
  change TT && emp 
|--
  EX queue_map_2 : partial_map, EX s_2 : St, EX rg_2 : G,
  “ (1 <= (out_i + 1)) ” &&
  “ ((out_i + 1) <= (state_vertex_count (s))) ” &&
  “ (((out_i - 1) + 1) <= ((state_vertex_count (s)) - 1)) ” &&
  “ (((out_i - 1) + 1) = ((out_i + 1) - 1)) ” &&
  “ (prim_heap_done_state g (0 : Int) s l_lowcost l_visited l_edge_parent queue_map X) ” &&
  “ (selected_edges_match_state g (0 : Int) s l_edge_parent) ” &&
  “ (prim_state_graph_matches rg_2 s) ” &&
  “ (prim_result_graph_matches_array_prefix (state_vertex_count (s)) ((out_i - 1) + 1) (l_out_u ++ (((@Znth Int) (((@Znth Int) (out_i) (l_edge_parent) ((0 : Int)))) (l_from_new) ((0 : Int))) :: (@List.nil Int))) (l_out_v ++ ((Znth ((@Znth Int) (out_i) (l_edge_parent) ((0 : Int))) l_to_new (0 : Int)) :: (@List.nil Int))) (l_out_wt ++ ((Znth ((@Znth Int) (out_i) (l_edge_parent) ((0 : Int))) l_weight_new (0 : Int)) :: (@List.nil Int))) g rg_2 l_edge_parent l_from_new l_to_new l_weight_new) ” &&
  “ (((out_i + 1) < (state_vertex_count (s))) -> (((0 : Int) <= ((@Znth Int) ((out_i + 1)) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) ((out_i + 1)) (l_edge_parent) ((0 : Int))) < (2 * m)))) ”
  &&  emp
  rw [PreH11] at PreH24 PreH28
  change s.graph_in_state=rg at PreH30
  rw [← PreH30,PreH16] at PreH31
  have hp := result_prefix_snoc PreH20 PreH21.prim_graph_valid PreH25 PreH27 PreH22 PreH28 ⟨PreH13,PreH14⟩ PreH31
  rw [← PreH27] at hp PreH32
  have hnext : out_i+1 < state_vertex_count s → 0 ≤ Znth (out_i+1) l_edge_parent 0 ∧ Znth (out_i+1) l_edge_parent 0 < 2*m :=
    fun h => PreH32 (out_i+1) ⟨by omega,h⟩
  have hmatch : prim_state_graph_matches s.graph_in_state s := rfl
  Exists queue_map s s.graph_in_state
  simp only [Int.sub_add_cancel]
  entailer!


theorem proof_of_prim_forward_star_heap_return_wit_1 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_return_wit_1
  right
  intro lf lt lw g src X n m queue_map_empty l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_out_u l_out_v l_out_wt queue_map s rg heap_capacity_2 out_i mst_idx from_new to_new weight_new first link lowcost visited edge_parent heap_size heap_pos heap_vertex heap_cost retval PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32
  change (naive_C_Rules.IntArray.full from_new (2 * m) l_from_new)
  ** (naive_C_Rules.IntArray.full to_new (2 * m) l_to_new)
  ** (naive_C_Rules.IntArray.full weight_new (2 * m) l_weight_new)
  ** (naive_C_Rules.IntArray.full first n l_first)
  ** (naive_C_Rules.IntArray.full link (2 * m) l_link)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
  ** (naive_C_Rules.IntArray.full visited n l_visited)
  ** (naive_C_Rules.IntArray.full edge_parent n l_edge_parent)
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size)
|--
  EX rg_2 : G, EX r_from_new : Int, EX r_to_new : Int, EX r_weight_new : Int, EX r_first : Int, EX r_link : Int, EX r_lowcost : Int, EX r_visited : Int, EX r_edge_parent : Int, EX r_heap_cost : Int, EX r_heap_vertex : Int, EX r_heap_pos : Int, EX r_heap_size : Int, EX r_queue_map : partial_map, EX l_from_new_ret : (List Int), EX l_to_new_ret : (List Int), EX l_weight_new_ret : (List Int), EX l_first_ret : (List Int), EX l_link_ret : (List Int), EX l_lowcost_ret : (List Int), EX l_visited_ret : (List Int), EX l_edge_parent_ret : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ” &&
  “ (prim_result_graph_matches_array n l_out_u l_out_v l_out_wt g rg_2) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  (naive_C_Rules.IntArray.full r_from_new (2 * m) l_from_new_ret)
  ** (naive_C_Rules.IntArray.full r_to_new (2 * m) l_to_new_ret)
  ** (naive_C_Rules.IntArray.full r_weight_new (2 * m) l_weight_new_ret)
  ** (naive_C_Rules.IntArray.full r_first n l_first_ret)
  ** (naive_C_Rules.IntArray.full r_link (2 * m) l_link_ret)
  ** (naive_C_Rules.IntArray.full r_lowcost n l_lowcost_ret)
  ** (naive_C_Rules.IntArray.full r_visited n l_visited_ret)
  ** (naive_C_Rules.IntArray.full r_edge_parent n l_edge_parent_ret)
  ** (store_heap r_heap_cost r_heap_vertex r_heap_pos n ((2 * m) + 2) r_queue_map r_heap_size)
  have hi : out_i=n := by omega
  have hm : mst_idx=n-1 := by omega
  change s.graph_in_state=rg at PreH28
  rw [PreH9] at PreH26
  rw [← PreH28,hm] at PreH29
  have hp := result_full_of_prefix PreH18 PreH23 PreH25 PreH26 PreH29
  have hsafe : safeExec (prim_state_graph_matches s.graph_in_state) (MonadLib.StateRelMonad.ret ()) X := by
    obtain ⟨st,he,hh⟩ := PreH32
    change st=s at he
    subst st
    exact ⟨s,rfl,hh⟩
  Exists s.graph_in_state from_new to_new weight_new first link lowcost visited edge_parent
    heap_cost heap_vertex heap_pos heap_size queue_map l_from_new l_to_new l_weight_new l_first l_link l_lowcost
  Exists l_visited l_edge_parent
  rw [PreH10]
  entailer!


theorem proof_of_prim_forward_star_heap_partial_solve_wit_38_pure : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_partial_solve_wit_38_pure := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_partial_solve_wit_38_pure
  right
  intro lf lt lw g src X from_arr to_arr weight_arr n m queue_map_empty l_first l_link l_from_new l_to_new l_weight_new queue_map_initial heap_capacity_2 heap_size out_u out_v out_wt from_new to_new weight_new first link lowcost visited edge_parent heap_pos heap_vertex heap_cost PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28
  change ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** (naive_C_Rules.IntArray.full from_arr m lf)
  ** (naive_C_Rules.IntArray.full to_arr m lt)
  ** (naive_C_Rules.IntArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (naive_C_Rules.IntArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (naive_C_Rules.IntArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (naive_C_Rules.IntArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (naive_C_Rules.IntArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (naive_C_Rules.IntArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (naive_C_Rules.IntArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (naive_C_Rules.IntArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (naive_C_Rules.IntArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (naive_C_Rules.IntArray.full lowcost n ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (naive_C_Rules.IntArray.full visited n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** (naive_C_Rules.IntArray.full edge_parent n ((@repeat_Z Int) ((-1)) (n)))
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_empty heap_size)
|--
  “ (((2 * m) + 2) <= heap_capacity) ”
  unfold heap_capacity
  entailer!


theorem proof_of_prim_forward_star_heap_partial_solve_wit_39_pure : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_partial_solve_wit_39_pure := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_partial_solve_wit_39_pure
  right
  intro lf lt lw g src X from_arr to_arr weight_arr n m queue_map_empty queue_map l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent s heap_capacity_2 chosen heap_size out_u out_v out_wt from_new to_new weight_new first link lowcost visited edge_parent heap_pos heap_vertex heap_cost PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33
  change ((( &( "min" ) )) # Int |->_)
  ** ((( &( "minIndex" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "chosen" ) )) # Int |-> (chosen))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** (naive_C_Rules.IntArray.full from_arr m lf)
  ** (naive_C_Rules.IntArray.full to_arr m lt)
  ** (naive_C_Rules.IntArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (naive_C_Rules.IntArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (naive_C_Rules.IntArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (naive_C_Rules.IntArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (naive_C_Rules.IntArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** (naive_C_Rules.IntArray.full to_new (2 * m) l_to_new)
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** (naive_C_Rules.IntArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (naive_C_Rules.IntArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (naive_C_Rules.IntArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** (naive_C_Rules.IntArray.full visited n l_visited)
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** (naive_C_Rules.IntArray.full edge_parent n l_edge_parent)
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size)
|--
  “ (((2 * m) + 2) <= heap_capacity) ”
  unfold heap_capacity
  entailer!


theorem proof_of_prim_forward_star_heap_partial_solve_wit_46_pure : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_partial_solve_wit_46_pure := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_partial_solve_wit_46_pure
  right
  intro lf lt lw g src X from_arr to_arr weight_arr n m queue_map_empty queue_map queue_map_cur current_edge selected l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost_cur l_edge_parent_cur queue_map_before s s_after heap_capacity_2 chosen heap_size min out_u out_v out_wt from_new to_new weight_new first link lowcost visited edge_parent heap_pos heap_vertex heap_cost PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47
  change (naive_C_Rules.IntArray.full edge_parent n ((@replace_Znth Int) ((Znth current_edge l_to_new (0 : Int))) (current_edge) (l_edge_parent_cur)))
  ** (naive_C_Rules.IntArray.full lowcost n ((@replace_Znth Int) ((Znth current_edge l_to_new (0 : Int))) ((Znth current_edge l_weight_new (0 : Int))) (l_lowcost_cur)))
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (selected) (1) (l_visited)))
  ** (naive_C_Rules.IntArray.full weight_new (2 * m) l_weight_new)
  ** ((( &( "edge_weight" ) )) # Int |-> ((Znth current_edge l_weight_new (0 : Int))))
  ** (naive_C_Rules.IntArray.full to_new (2 * m) l_to_new)
  ** ((( &( "to_node" ) )) # Int |-> ((Znth current_edge l_to_new (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "heap_capacity" ) )) # Int |-> (heap_capacity_2))
  ** ((( &( "chosen" ) )) # Int |-> (chosen))
  ** ((( &( "heap_size" ) )) # Int |-> (heap_size))
  ** ((( &( "cur_edge" ) )) # Int |-> (current_edge))
  ** ((( &( "from_arr" ) )) # Ptr |-> (from_arr))
  ** ((( &( "to_arr" ) )) # Ptr |-> (to_arr))
  ** ((( &( "weight_arr" ) )) # Ptr |-> (weight_arr))
  ** ((( &( "min" ) )) # Int |-> (min))
  ** (naive_C_Rules.IntArray.full from_arr m lf)
  ** (naive_C_Rules.IntArray.full to_arr m lt)
  ** (naive_C_Rules.IntArray.full weight_arr m lw)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (naive_C_Rules.IntArray.undef_full out_u (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (naive_C_Rules.IntArray.undef_full out_v (n - 1))
  ** ((( &( "out_wt" ) )) # Ptr |-> (out_wt))
  ** (naive_C_Rules.IntArray.undef_full out_wt (n - 1))
  ** ((( &( "from_new" ) )) # Ptr |-> (from_new))
  ** (naive_C_Rules.IntArray.full from_new (2 * m) l_from_new)
  ** ((( &( "to_new" ) )) # Ptr |-> (to_new))
  ** ((( &( "weight_new" ) )) # Ptr |-> (weight_new))
  ** ((( &( "first" ) )) # Ptr |-> (first))
  ** (naive_C_Rules.IntArray.full first n l_first)
  ** ((( &( "link" ) )) # Ptr |-> (link))
  ** (naive_C_Rules.IntArray.full link (2 * m) l_link)
  ** ((( &( "lowcost" ) )) # Ptr |-> (lowcost))
  ** ((( &( "visited" ) )) # Ptr |-> (visited))
  ** ((( &( "edge_parent" ) )) # Ptr |-> (edge_parent))
  ** ((( &( "heap_pos" ) )) # Ptr |-> (heap_pos))
  ** ((( &( "heap_vertex" ) )) # Ptr |-> (heap_vertex))
  ** ((( &( "heap_cost" ) )) # Ptr |-> (heap_cost))
  ** (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size)
  ** ((( &( "minIndex" ) )) # Int |->_)
|--
  “ (heap_size < ((2 * m) + 2)) ” &&
  “ (((2 * m) + 2) <= heap_capacity) ” &&
  “ (partial_map_update_or_add_pre queue_map_cur (Znth current_edge l_to_new (0 : Int)) (Znth current_edge l_weight_new (0 : Int))) ”
  sep_apply (keep_heap_bound heap_cost heap_vertex heap_pos n heap_capacity_2 heap_size queue_map_cur)
  pureIntros
  have hn := connected_array_graph_vertex_count_le_twice_edges PreH44 PreH45.prim_connected (by omega)
  have hp := scan_map_prefix_update_or_add_pre PreH40.2.2.2.2.2.1 PreH19
  unfold heap_capacity
  entailer!


theorem proof_of_prim_forward_star_heap_low_level_spec_entail_high_level_spec : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_low_level_spec_entail_high_level_spec := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_goal.prim_forward_star_heap_low_level_spec_entail_high_level_spec
  intro lf lt lw g src from_arr to_arr weight_arr n m
  pureIntros
  have henv : PrimEnv g src := by assumption
  let X : Unit → St → Prop := fun _ st => return_is_mst g st.graph_in_state
  have hsafe : safeExec (initStPred g src) (Prim2 g) X := by
    refine ⟨initSt g src,rfl,?_⟩
    intro r st hr
    exact Prim2_correct_concrete g src henv _ r st rfl hr
  Exists lf lt lw g src X
  entailer!
  apply Automation.allp_right_rule
  intro retval
  apply Automation.apply_sepcon_adjoint_rule
  Intros lru lrv lrwt rg rfrom rto rweight rfirst rlink rlow rvis redge rheapc rheapv rheappos rsize rqmap lfrom lto lweight
  Intros lfirst llink llow lvis ledge retu retv retwt
  pureIntros
  have hr : safeExec (prim_state_graph_matches rg) (MonadLib.StateRelMonad.ret ()) X := by assumption
  obtain ⟨st,hst,ht⟩ := hr
  have hresult : return_is_mst g rg := by
    have hh := ht () st ⟨rfl,rfl⟩
    change return_is_mst g st.graph_in_state at hh
    change st.graph_in_state=rg at hst
    exact hst ▸ hh
  Exists lru lrv lrwt rg rfrom rto rweight rfirst rlink rlow rvis redge rheapc rheapv rheappos rsize rqmap lfrom lto lweight
  Exists lfirst llink llow lvis ledge retu retv retwt
  entailer!


end SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_proof_manual
