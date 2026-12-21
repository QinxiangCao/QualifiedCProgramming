import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal
import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_proof_auto
import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_proof_lib

set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]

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

private theorem keep_array_length (p n : Int) (xs : List Int) :
    naive_C_Rules.IntArray.full p n xs |-- “ Zlength xs = n ” && naive_C_Rules.IntArray.full p n xs := by
  intro heap h
  exact ⟨naive_C_Rules.IntArray.full_Zlength p n xs heap h,h⟩



theorem proof_of_prim_entail_wit_1 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_1
  right
  intro lf lt lw g src X n m retval retval_2 retval_3 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11
  change (naive_C_Rules.IntArray.undef_full retval_3 (2 * m))
  ** (naive_C_Rules.IntArray.undef_full retval_2 (2 * m))
  ** (naive_C_Rules.IntArray.undef_full retval (2 * m))
|--
  EX l_from_new_prefix : (List Int), EX l_to_new_prefix : (List Int), EX l_weight_new_prefix : (List Int),
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ ((2 * m) < INT_MAX) ” &&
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
  have hm := array_graph_edge_count PreH10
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


theorem proof_of_prim_entail_wit_2 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_2
  right
  intro lf lt lw g src X n m l_from_new_prefix l_to_new_prefix l_weight_new_prefix i from_new to_new weight_new PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15
  change (naive_C_Rules.IntArray.seg weight_new (0 : Int) (((2 * i) + 1) + 1) ((l_weight_new_prefix ++ ((Znth i lw (0 : Int)) :: (@List.nil Int))) ++ ((Znth i lw (0 : Int)) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.seg to_new (0 : Int) (((2 * i) + 1) + 1) ((l_to_new_prefix ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))) ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.seg from_new (0 : Int) (((2 * i) + 1) + 1) ((l_from_new_prefix ++ ((Znth i lf (0 : Int)) :: (@List.nil Int))) ++ ((Znth i lt (0 : Int)) :: (@List.nil Int))))
|--
  EX l_from_new_prefix_2 : (List Int), EX l_to_new_prefix_2 : (List Int), EX l_weight_new_prefix_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ ((2 * m) < INT_MAX) ” &&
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
  have hp := directed_array_graph_prefix_snoc PreH12 PreH14 ⟨PreH7, PreH1⟩
  Exists ((l_from_new_prefix ++ [Znth i lf 0]) ++ [Znth i lt 0])
    ((l_to_new_prefix ++ [Znth i lt 0]) ++ [Znth i lf 0])
    ((l_weight_new_prefix ++ [Znth i lw 0]) ++ [Znth i lw 0])
  rw [show 2*i+1+1 = 2*(i+1) by omega]
  entailer!


theorem proof_of_prim_entail_wit_3 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_3 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_3
  right
  intro lf lt lw g src X n m l_from_new_prefix l_to_new_prefix l_weight_new_prefix i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15
  change TT && emp 
|--
  “ (directed_array_graph g l_from_new_prefix l_to_new_prefix l_weight_new_prefix) ” &&
  “ (((@repeat_Z Int) ((-1)) ((0 : Int))) = (@List.nil Int)) ”
  &&  emp
  have hm := array_graph_edge_count PreH12
  have hp := directed_array_graph_prefix_finish PreH14 (by omega)
  have hz : repeat_Z (-1 : Int) 0 = [] := rfl
  entailer!


theorem proof_of_prim_entail_wit_4 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_4 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_4
  right
  intro lf lt lw g src X n m l_from_new l_to_new l_weight_new i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15
  change TT && emp 
|--
  “ ((((@repeat_Z Int) ((-1)) (i)) ++ ((-1) :: (@List.nil Int))) = ((@repeat_Z Int) ((-1)) ((i + 1)))) ”
  &&  emp
  have hr : repeat_Z (-1 : Int) i ++ [-1] = repeat_Z (-1) (i+1) :=
    (naive_C_Rules.repeat_Z_tail (-1) i PreH7).symm
  entailer!


theorem proof_of_prim_entail_wit_5 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_5 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_5
  right
  intro lf lt lw g src X n m l_from_new l_to_new l_weight_new i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15
  change TT && emp 
|--
  “ (((@repeat_Z Int) ((-1)) (i)) = ((@repeat_Z Int) ((-1)) (n))) ” &&
  “ (((@repeat_Z Int) ((-1)) ((0 : Int))) = (@List.nil Int)) ”
  &&  emp
  have hi : i = n := by omega
  have hz : repeat_Z (-1 : Int) 0 = [] := rfl
  subst i
  entailer!


theorem proof_of_prim_entail_wit_6 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_6 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_6
  right
  intro lf lt lw g src X n m l_from_new l_to_new l_weight_new i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15
  change TT && emp 
|--
  “ ((((@repeat_Z Int) ((-1)) (i)) ++ ((-1) :: (@List.nil Int))) = ((@repeat_Z Int) ((-1)) ((i + 1)))) ”
  &&  emp
  have hr : repeat_Z (-1 : Int) i ++ [-1] = repeat_Z (-1) (i+1) :=
    (naive_C_Rules.repeat_Z_tail (-1) i PreH7).symm
  entailer!


theorem proof_of_prim_entail_wit_7 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_7 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_7
  right
  intro lf lt lw g src X n m l_from_new l_to_new l_weight_new i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15
  change TT && emp 
|--
  “ (first_link_matches_inserted_vertex_directed_edges g (0 : Int) l_from_new ((@repeat_Z Int) ((-1)) (n)) ((@repeat_Z Int) ((-1)) (i))) ”
  &&  emp
  have hm := array_graph_edge_count PreH12
  have hn := array_graph_vertex_count PreH12
  have hl1 : Zlength (repeat_Z (-1 : Int) n) = n := by
    simp only [repeat_Z, Zlength, List.length_replicate, Int.ofNat_eq_coe]; omega
  have hl2 : Zlength (repeat_Z (-1 : Int) i) = i := by
    simp only [repeat_Z, Zlength, List.length_replicate, Int.ofNat_eq_coe]; omega
  have hp := first_link_matches_inserted_vertex_directed_edges_empty
    (g := g) (f := l_from_new) (first := repeat_Z (-1) n) (link := repeat_Z (-1) i)
    (by omega) (by omega) (by
      intro v hv
      have hb := array_graph_vertex_range PreH12 hv
      exact Znth_repeat_lt 0 n.toNat v (-1) (by
        simp only [Int.ofNat_eq_coe, Int.toNat_of_nonneg (show 0 ≤ n by omega)]
        exact hb))
  entailer!


theorem proof_of_prim_entail_wit_8 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_8 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_8
  right
  intro lf lt lw g src X n m l_first l_link l_from_new l_to_new l_weight_new i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16
  change TT && emp 
|--
  “ ((Znth i l_from_new (0 : Int)) < n) ” &&
  “ ((0 : Int) <= (Znth i l_from_new (0 : Int))) ”
  &&  emp
  have hb := directed_array_graph_from_range PreH12 PreH14 PreH9 PreH10 ⟨PreH7, PreH1⟩
  entailer!


theorem proof_of_prim_entail_wit_9 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_9 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_9
  right
  intro lf lt lw g src X n m l_first l_link l_from_new l_to_new l_weight_new i u PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18
  change TT && emp 
|--
  “ (first_link_matches_inserted_vertex_directed_edges g (i + 1) l_from_new ((@replace_Znth Int) (u) (i) (l_first)) ((@replace_Znth Int) (i) ((Znth u l_first (0 : Int))) (l_link))) ”
  &&  emp
  have hn := array_graph_vertex_count PreH14
  have hm := array_graph_edge_count PreH14
  have hfirst : Zlength l_first = n := PreH17.1.trans hn
  have hlink : Zlength l_link = 2*m := by rw [PreH17.2.1, hm]
  have hu := array_graph_vertex_in PreH14 ⟨PreH9, PreH10⟩
  have hp := first_link_matches_inserted_vertex_directed_edges_insert PreH17 hu
    (by intro v hv; rw [hfirst]; exact array_graph_vertex_range PreH14 hv)
    (by rw [hlink]; exact ⟨PreH6, PreH7⟩) PreH8.symm
  entailer!


theorem proof_of_prim_entail_wit_10 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_10 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_10
  right
  intro lf lt lw g src X n m l_first l_link l_from_new l_to_new l_weight_new i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16
  change TT && emp 
|--
  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link) ” &&
  “ (((@repeat_Z Int) (1000000000) ((0 : Int))) = (@List.nil Int)) ” &&
  “ (((@repeat_Z Int) ((0 : Int)) ((0 : Int))) = (@List.nil Int)) ” &&
  “ (((@repeat_Z Int) ((-1)) ((0 : Int))) = (@List.nil Int)) ”
  &&  emp
  have hm := array_graph_edge_count PreH12
  have hi : i = 2*graph_edge_count g := by omega
  have hp := first_link_matches_inserted_vertex_directed_edges_finish (hi ▸ PreH15)
  have h0 : repeat_Z (0 : Int) 0 = [] := rfl
  have h1 : repeat_Z (-1 : Int) 0 = [] := rfl
  have h2 : repeat_Z (1000000000 : Int) 0 = [] := rfl
  entailer!


theorem proof_of_prim_entail_wit_11 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_11 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_11
  right
  intro lf lt lw g src X n m l_first l_link l_from_new l_to_new l_weight_new i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16
  change TT && emp 
|--
  “ ((((@repeat_Z Int) ((-1)) (i)) ++ ((-1) :: (@List.nil Int))) = ((@repeat_Z Int) ((-1)) ((i + 1)))) ” &&
  “ ((((@repeat_Z Int) ((0 : Int)) (i)) ++ ((0 : Int) :: (@List.nil Int))) = ((@repeat_Z Int) ((0 : Int)) ((i + 1)))) ” &&
  “ ((((@repeat_Z Int) (1000000000) (i)) ++ (1000000000 :: (@List.nil Int))) = ((@repeat_Z Int) (1000000000) ((i + 1)))) ”
  &&  emp
  have h0 := (naive_C_Rules.repeat_Z_tail (0 : Int) i PreH7).symm
  have h1 := (naive_C_Rules.repeat_Z_tail (-1 : Int) i PreH7).symm
  have h2 := (naive_C_Rules.repeat_Z_tail (1000000000 : Int) i PreH7).symm
  entailer!


theorem proof_of_prim_entail_wit_12 : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_12 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_12
  right
  intro lf lt lw g src X n m l_first l_link l_from_new l_to_new l_weight_new i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16
  change TT && emp 
|--
  “ (((@repeat_Z Int) (1000000000) (i)) = ((@repeat_Z Int) (1000000000) (n))) ” &&
  “ (((@repeat_Z Int) ((0 : Int)) (i)) = ((@repeat_Z Int) ((0 : Int)) (n))) ” &&
  “ (((@repeat_Z Int) ((-1)) (i)) = ((@repeat_Z Int) ((-1)) (n))) ”
  &&  emp
  have hi : i = n := by omega
  subst i
  entailer!


theorem proof_of_prim_entail_wit_14_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_14_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_14_boot
  right
  intro lf lt lw g src X n m l_first l_link l_from_new l_to_new l_weight_new l_first_2 l_link_2 l_from_new_2 l_to_new_2 l_weight_new_2 i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27
  change TT && emp 
|--
  EX s : St,
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (((0 : Int) = (0 : Int)) -> ((1000000000 = 1000000000) ∧ ((-1) = (-1)))) ” &&
  “ ((1 <= (0 : Int)) -> ((1000000000 = (0 : Int)) ∧ ((-1) = (0 : Int)))) ” &&
  “ (((-1) ≠ (-1)) -> (((0 : Int) <= (-1)) ∧ ((-1) < (0 : Int)))) ”
  &&  emp
  Exists (initSt g src)
  entailer!


theorem proof_of_prim_entail_wit_15_1_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_15_1_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_15_1_boot
  right
  intro lf lt lw g src X n m l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent s j i min minIndex PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25
  change TT && emp 
|--
  EX s_2 : St,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ (((j + 1) = (0 : Int)) -> (((Znth j ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) (0 : Int)) = 1000000000) ∧ (j = (-1)))) ” &&
  “ ((1 <= (j + 1)) -> (((Znth j ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) (0 : Int)) = (0 : Int)) ∧ (j = (0 : Int)))) ” &&
  “ ((j ≠ (-1)) -> (((0 : Int) <= j) ∧ (j < (j + 1)))) ”
  &&  emp
  have hl : Zlength (repeat_Z (1000000000 : Int) n) = n := by
    simp only [repeat_Z, Zlength, List.length_replicate, Int.ofNat_eq_coe]; omega
  have hj : j = 0 := by
    by_contra hj
    have hm := PreH21 (by omega)
    rw [PreH23, Znth_replace_Znth_Diff 0 _ 0 j 0 (by rw [hl]; omega) (by rw [hl]; omega) (Ne.symm hj)] at PreH1
    change Znth j (AUXLib.«repeat» 1000000000 n.toNat) 0 < min at PreH1
    rw [Znth_repeat_lt 0 n.toNat j 1000000000 (by simp only [Int.ofNat_eq_coe]; omega)] at PreH1
    omega
  have hz : Znth j (replace_Znth 0 0 (repeat_Z (1000000000 : Int) n)) 0 = 0 := by
    rw [hj, Znth_replace_Znth_Same 0 _ 0 0 (by rw [hl]; omega)]
  Exists s
  entailer!


theorem proof_of_prim_entail_wit_15_2_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_15_2_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_15_2_boot
  right
  intro lf lt lw g src X n m l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent s j i minIndex min PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30
  change TT && emp 
|--
  EX s_2 : St,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) (((state_vertex_count (s)) - 1))) X) ” &&
  “ (parent_edges_match_state g (0 : Int) s l_edge_parent) ” &&
  “ (((state_vertex_count (s)) < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000)) ” &&
  “ (min_vertex_in_range g s (j + 1) 1000000000 j l_lowcost l_edge_parent) ” &&
  “ ((j = (-1)) -> ((Znth j l_lowcost (0 : Int)) = 1000000000)) ” &&
  “ ((j ≠ (-1)) -> ((Znth j l_lowcost (0 : Int)) = ((@Znth Int) (j) (l_lowcost) ((0 : Int))))) ” &&
  “ ((j ≠ (-1)) -> (((0 : Int) <= j) ∧ (j < (j + 1)))) ”
  &&  emp
  have hlt : Znth j l_lowcost 0 < 1000000000 := by
    rcases PreH27 with ⟨he,_⟩ | ⟨hc,hi,_⟩
    · have heq := PreH28 he; omega
    · have hb := (SumLib.In_Zrange 0 j minIndex).mpr hi
      have heq := PreH29 (by omega)
      have hc' := candidate_vertex_cost_lt hc
      omega
  have hc := candidate_vertex_from_lowcost_lt_inf PreH14 PreH22 PreH25 ⟨PreH9, PreH3⟩ PreH2 hlt
  have hm := min_vertex_in_range_take_current PreH9 hc PreH27 (by
    intro hidx; rw [← PreH29 hidx]; omega)
  Exists s
  rw [PreH8] at PreH24
  rw [← PreH23] at PreH20 PreH26
  entailer!


theorem proof_of_prim_entail_wit_15_3_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_15_3_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_15_3_boot
  right
  intro lf lt lw g src X n m l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent s j i min minIndex PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25
  change TT && emp 
|--
  EX s_2 : St,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ (((j + 1) = (0 : Int)) -> ((min = 1000000000) ∧ (minIndex = (-1)))) ” &&
  “ ((1 <= (j + 1)) -> ((min = (0 : Int)) ∧ (minIndex = (0 : Int)))) ” &&
  “ ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < (j + 1)))) ”
  &&  emp
  have hl : Zlength (repeat_Z (1000000000 : Int) n) = n := by
    simp only [repeat_Z, Zlength, List.length_replicate, Int.ofNat_eq_coe]; omega
  have hj : j ≠ 0 := by
    intro hj
    have hm := PreH20 hj
    rw [PreH23, hj, Znth_replace_Znth_Same 0 _ 0 0 (by rw [hl]; omega)] at PreH1
    omega
  have hm := PreH21 (by omega)
  Exists s
  entailer!


theorem proof_of_prim_entail_wit_15_4_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_15_4_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_15_4_boot
  right
  intro lf lt lw g src X n m l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent s j i minIndex min PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30
  change TT && emp 
|--
  EX s_2 : St,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) (((state_vertex_count (s)) - 1))) X) ” &&
  “ (parent_edges_match_state g (0 : Int) s l_edge_parent) ” &&
  “ (((state_vertex_count (s)) < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000)) ” &&
  “ (min_vertex_in_range g s (j + 1) 1000000000 minIndex l_lowcost l_edge_parent) ” &&
  “ ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < (j + 1)))) ”
  &&  emp
  have hm := min_vertex_in_range_skip_not_better_from_value PreH9 PreH27 PreH1 PreH28 PreH29
  Exists s
  rw [PreH8] at PreH24
  rw [← PreH23] at PreH20 PreH26
  entailer!


theorem proof_of_prim_entail_wit_15_5_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_15_5_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_15_5_boot
  right
  intro lf lt lw g src X n m l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent s j i min minIndex PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24
  change TT && emp 
|--
  EX s_2 : St,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ (((j + 1) = (0 : Int)) -> ((min = 1000000000) ∧ (minIndex = (-1)))) ” &&
  “ ((1 <= (j + 1)) -> ((min = (0 : Int)) ∧ (minIndex = (0 : Int)))) ” &&
  “ ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < (j + 1)))) ”
  &&  emp
  rw [PreH23] at PreH1
  change Znth j (AUXLib.«repeat» 0 n.toNat) 0 ≠ 0 at PreH1
  rw [Znth_repeat] at PreH1
  exact (PreH1 rfl).elim


theorem proof_of_prim_entail_wit_15_6_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_15_6_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_15_6_boot
  right
  intro lf lt lw g src X n m l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent s j i minIndex min PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29
  change TT && emp 
|--
  EX s_2 : St,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) (((state_vertex_count (s)) - 1))) X) ” &&
  “ (parent_edges_match_state g (0 : Int) s l_edge_parent) ” &&
  “ (((state_vertex_count (s)) < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000)) ” &&
  “ (min_vertex_in_range g s (j + 1) 1000000000 minIndex l_lowcost l_edge_parent) ” &&
  “ ((minIndex ≠ (-1)) -> (((0 : Int) <= minIndex) ∧ (minIndex < (j + 1)))) ”
  &&  emp
  have hgv := array_graph_vertex_in PreH13 ⟨PreH8, PreH2⟩
  have hv := (PreH21 j hgv).mp PreH1
  have hm := min_vertex_in_range_skip_not_candidate PreH8 (fun hc => hc.2.1 hv) PreH26
  Exists s
  rw [PreH7] at PreH23
  rw [← PreH22] at PreH19 PreH25
  entailer!


theorem proof_of_prim_entail_wit_16_1_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_16_1_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_16_1_boot
  right
  intro lf lt lw g src X n m l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent s j i min minIndex PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23
  change TT && emp 
|--
  EX s_2 : St,
  “ (j = n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ (min = (0 : Int)) ” &&
  “ (minIndex = (0 : Int)) ”
  &&  emp
  have hm := PreH19 (by omega)
  Exists s
  entailer!


theorem proof_of_prim_entail_wit_16_2_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_16_2_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_16_2_boot
  right
  intro lf lt lw g src X n m l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent s j i minIndex min PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28
  change TT && emp 
|--
  EX s_2 : St,
  “ (j = n) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s)) (Prim2_loop (g) (((state_vertex_count (s)) - 1))) X) ” &&
  “ (parent_edges_match_state g (0 : Int) s l_edge_parent) ” &&
  “ (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000) ” &&
  “ (minIndex ≠ (-1)) ” &&
  “ (min = ((@Znth Int) (minIndex) (l_lowcost) ((0 : Int)))) ” &&
  “ (selected_parent_edge_is_min_cut_edge g s l_edge_parent minIndex) ” &&
  “ (min_vertex_in_range g s n 1000000000 minIndex l_lowcost l_edge_parent) ”
  &&  emp
  have hj : j = n := by omega
  rw [hj] at PreH25 PreH28
  have hc := PreH24 PreH17
  have hne := min_vertex_in_range_not_minus_one hc PreH25
  have hm := PreH27 hne
  have hb := PreH28 hne
  have hp := min_vertex_parent_is_min_cut_edge PreH12 PreH23 PreH25 hne
  rw [PreH6] at PreH22
  rw [← PreH21] at PreH18
  Exists s
  entailer!


theorem proof_of_prim_entail_wit_17_1_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_17_1_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_17_1_boot
  right
  intro lf lt lw g src X n m l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent s minIndex i min PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22
  change TT && emp 
|--
  EX s_2 : St, EX s_after : St,
  “ (((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (n)))) = ((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (n))))) ” &&
  “ (selected_state_after_add g (0 : Int) (0 : Int) n s_2 s_after l_from_new l_to_new ((@repeat_Z Int) ((-1)) (n)) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) ((@repeat_Z Int) ((0 : Int)) (n)) (0 : Int)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) ((0 : Int))) X) ” &&
  “ ((state_vertex_count (s_after)) = ((0 : Int) + 1)) ” &&
  “ (parent_edges_match_state g (0 : Int) s_after ((@repeat_Z Int) ((-1)) (n))) ” &&
  “ (scan_minIndex_adjacency_prefix_update g s_after l_from_new l_first l_link l_to_new l_weight_new (0 : Int) (Znth (0 : Int) l_first (0 : Int)) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) ((@repeat_Z Int) ((-1)) (n)) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) ((@repeat_Z Int) ((-1)) (n))) ”
  &&  emp
  have hsrc : (0 : Int) ∈ g.graph_vertices := array_graph_vertex_in PreH12 (by omega)
  have hvis := init_visited_matches PreH12 hsrc
  have hsel : selected_state_after_add g 0 0 n s (initSt g 0) l_from_new l_to_new
      (repeat_Z (-1) n) (replace_Znth 0 0 (repeat_Z 1000000000 n)) (repeat_Z 0 n) 0 :=
    Or.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl,hvis⟩
  have hsafe : safeExec (prim_state_is (initSt g 0)) (Prim2_loop g 0) X := by
    rw [PreH6] at PreH17
    exact PreH17
  have hcount := initSt_state_vertex_count g 0
  have hparents := initSt_parent_edges_match_state g 0 (repeat_Z (-1) n)
  have hscan := scan_minIndex_adjacency_prefix_start (s := initSt g 0)
    (t := l_to_new) (w := l_weight_new) (lc := replace_Znth 0 0 (repeat_Z 1000000000 n))
    (ep := repeat_Z (-1) n) PreH15 hsrc
  Exists s (initSt g 0)
  entailer!


theorem proof_of_prim_entail_wit_17_2_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_17_2_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_17_2_boot
  left
  intro lf lt lw g src X from_arr to_arr weight_arr n m l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent s minIndex i min out_u out_v out_wt from_new to_new weight_new first link lowcost visited edge_parent PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28
  change (naive_C_Rules.IntArray.full first n l_first)
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited)))
  ** (naive_C_Rules.IntArray.full from_arr m lf)
  ** (naive_C_Rules.IntArray.full to_arr m lt)
  ** (naive_C_Rules.IntArray.full weight_arr m lw)
  ** (naive_C_Rules.IntArray.undef_full out_u (n - 1))
  ** (naive_C_Rules.IntArray.undef_full out_v (n - 1))
  ** (naive_C_Rules.IntArray.undef_full out_wt (n - 1))
  ** (naive_C_Rules.IntArray.full from_new (2 * m) l_from_new)
  ** (naive_C_Rules.IntArray.full to_new (2 * m) l_to_new)
  ** (naive_C_Rules.IntArray.full weight_new (2 * m) l_weight_new)
  ** (naive_C_Rules.IntArray.full link (2 * m) l_link)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
  ** (naive_C_Rules.IntArray.full edge_parent n l_edge_parent)
|--
  EX l_first_2 : (List Int), EX l_link_2 : (List Int), EX l_from_new_2 : (List Int), EX l_to_new_2 : (List Int), EX l_weight_new_2 : (List Int), EX l_lowcost_2 : (List Int), EX l_visited_2 : (List Int), EX l_edge_parent_2 : (List Int), EX l_lowcost_cur : (List Int), EX l_edge_parent_cur : (List Int), EX s_2 : St, EX s_after : St, EX x_u : Int, EX x_v : Int, EX s_next : St,
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ ((2 * m) < INT_MAX) ” &&
  “ (src = (0 : Int)) ” &&
  “ (minIndex ≠ (-1)) ” &&
  “ ((0 : Int) <= minIndex) ” &&
  “ (minIndex < n) ” &&
  “ forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lf) ((0 : Int)))) ∧ (((@Znth Int) (a) (lf) ((0 : Int))) < n))) ” &&
  “ forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lt) ((0 : Int)))) ∧ (((@Znth Int) (a) (lt) ((0 : Int))) < n))) ” &&
  “ forall (a : Int), ((((0 : Int) <= a) ∧ (a < m)) -> (((0 : Int) <= ((@Znth Int) (a) (lw) ((0 : Int)))) ∧ (((@Znth Int) (a) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2) ” &&
  “ (first_link_matches_vertex_directed_edges g l_from_new_2 l_first_2 l_link_2) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 l_visited_2) ” &&
  “ ((state_vertex_count (s_2)) = i) ” &&
  “ (parent_edges_match_state g src s_2 l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost_2 l_edge_parent_2 1000000000) ” &&
  “ (min = ((@Znth Int) (minIndex) (l_lowcost_2) ((0 : Int)))) ” &&
  “ (selected_parent_edge_is_min_cut_edge g s_2 l_edge_parent_2 minIndex) ” &&
  “ (selected_parent_pair g s_2 l_from_new_2 l_to_new_2 l_edge_parent_2 minIndex x_u x_v) ” &&
  “ (selected_parent_add_to_mst g s_2 s_next l_from_new_2 l_to_new_2 l_edge_parent_2 minIndex) ” &&
  “ (visited_matches_state g s_next ((@replace_Znth Int) (minIndex) (1) (l_visited_2))) ” &&
  “ ((state_vertex_count (s_next)) = (i + 1)) ” &&
  “ (parent_edges_match_state g src s_next l_edge_parent_2) ” &&
  “ (min_vertex_in_range g s_2 n 1000000000 minIndex l_lowcost_2 l_edge_parent_2) ” &&
  “ (selected_state_after_add g src i n s_2 s_after l_from_new_2 l_to_new_2 l_edge_parent_2 l_lowcost_2 l_visited_2 minIndex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X) ” &&
  “ ((state_vertex_count (s_after)) = (i + 1)) ” &&
  “ (parent_edges_match_state g src s_after l_edge_parent_cur) ” &&
  “ (scan_minIndex_adjacency_prefix_update g s_after l_from_new_2 l_first_2 l_link_2 l_to_new_2 l_weight_new_2 minIndex (Znth minIndex l_first (0 : Int)) l_lowcost_2 l_edge_parent_2 l_lowcost_cur l_edge_parent_cur) ”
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
  ** (naive_C_Rules.IntArray.full visited n ((@replace_Znth Int) (minIndex) (1) (l_visited_2)))
  ** (naive_C_Rules.IntArray.full edge_parent n l_edge_parent_cur)
  sep_apply (keep_array_length visited n (replace_Znth minIndex 1 l_visited))
  pureIntros
  have hlen : Zlength (replace_Znth minIndex 1 l_visited) = n := by assumption
  rw [Zlength_replace_Znth] at hlen
  have hc : candidate_vertex g s l_lowcost l_edge_parent 1000000000 minIndex := by
    rcases PreH28 with ⟨he,_⟩ | ⟨hc,_,_⟩
    · exact (PreH1 he).elim
    · exact hc
  obtain ⟨u,hpair⟩ := is_cut_edge_to_vertex_pair (f := l_from_new) (t := l_to_new) hc.2.2.2.2.2.1.1
  obtain ⟨sn,hadd⟩ := selected_parent_add_to_mst_exists PreH13.prim_graph_valid PreH19 hpair
  have hv := selected_parent_add_to_mst_visited_matches hadd PreH20
    (by rw [hlen]; exact ⟨PreH7,PreH8⟩)
    (by intro v hv; rw [hlen]; exact array_graph_vertex_range PreH12 hv)
  have hcount := selected_parent_add_to_mst_state_vertex_count PreH19 hadd
  have hp := selected_parent_add_to_mst_parent_edges_match PreH22 hc.1 hc.2.2.2.1 hadd
  have hsel : selected_state_after_add g src i n s sn l_from_new l_to_new l_edge_parent l_lowcost l_visited minIndex :=
    Or.inr ⟨⟨PreH16,PreH17⟩,PreH19,PreH20,PreH23,PreH27,u,minIndex,hpair,hadd,hv⟩
  have hsafe := selected_parent_prim2_loop_step PreH13.prim_graph_valid PreH12 PreH16 PreH17 PreH18 PreH27 hadd
  have hscan := scan_minIndex_adjacency_prefix_start (s := sn) (t := l_to_new) (w := l_weight_new)
    (lc := l_lowcost) (ep := l_edge_parent) PreH15 hc.1
  Exists l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost l_edge_parent s sn u minIndex sn
  entailer!


theorem proof_of_prim_entail_wit_18_1_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_18_1_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_18_1_boot
  right
  intro lf lt lw g src X n m current_e l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost_cur l_edge_parent_cur s s_after minIndex x_u x_v s_next i min PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42
  change TT && emp 
|--
  EX current_e_2 : Int, EX l_edge_parent_2 : (List Int), EX s_2 : St, EX s_after_2 : St, EX x_u_2 : Int, EX x_v_2 : Int, EX s_next_2 : St,
  “ ((Znth current_e l_link (0 : Int)) = ((@Znth Int) (current_e_2) (l_link) ((0 : Int)))) ” &&
  “ ((0 : Int) <= current_e_2) ” &&
  “ (current_e_2 < (2 * m)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) ((state_vertex_count (s)))) X) ” &&
  “ (parent_edges_match_state g (0 : Int) s l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s l_lowcost l_edge_parent_2 1000000000) ” &&
  “ (selected_parent_edge_is_min_cut_edge g s l_edge_parent_2 minIndex) ” &&
  “ (selected_parent_pair g s l_from_new l_to_new l_edge_parent_2 minIndex x_u_2 x_v_2) ” &&
  “ (selected_parent_add_to_mst g s s_next_2 l_from_new l_to_new l_edge_parent_2 minIndex) ” &&
  “ (visited_matches_state g s_next_2 ((@replace_Znth Int) (minIndex) (1) (l_visited))) ” &&
  “ ((state_vertex_count (s_next_2)) = ((state_vertex_count (s)) + 1)) ” &&
  “ (parent_edges_match_state g (0 : Int) s_next_2 l_edge_parent_2) ” &&
  “ (min_vertex_in_range g s n 1000000000 minIndex l_lowcost l_edge_parent_2) ” &&
  “ (selected_state_after_add g (0 : Int) (state_vertex_count (s)) n s s_after_2 l_from_new l_to_new l_edge_parent_2 l_lowcost l_visited minIndex) ” &&
  “ ((state_vertex_count (s_after_2)) = ((state_vertex_count (s)) + 1)) ” &&
  “ (parent_edges_match_state g (0 : Int) s_after_2 ((@replace_Znth Int) ((Znth current_e l_to_new (0 : Int))) (current_e) (l_edge_parent_cur))) ” &&
  “ (scan_minIndex_adjacency_prefix_update g s_after_2 l_from_new l_first l_link l_to_new l_weight_new minIndex (Znth current_e l_link (0 : Int)) l_lowcost l_edge_parent_2 ((@replace_Znth Int) ((Znth current_e l_to_new (0 : Int))) ((Znth current_e l_weight_new (0 : Int))) (l_lowcost_cur)) ((@replace_Znth Int) ((Znth current_e l_to_new (0 : Int))) (current_e) (l_edge_parent_cur))) ”
  &&  emp
  have hcut := current_scan_cut_of_unvisited PreH19 PreH21 PreH20 PreH38 PreH42 PreH7 PreH2
  have hone : scan_one_directed_edge_update g s_after l_to_new l_weight_new l_lowcost_cur l_edge_parent_cur current_e (replace_Znth (Znth current_e l_to_new 0) (Znth current_e l_weight_new 0) l_lowcost_cur) (replace_Znth (Znth current_e l_to_new 0) current_e l_edge_parent_cur) :=
    Or.inl ⟨hcut,PreH1,rfl,rfl⟩
  have hparents := scan_one_parent_edges_match_state PreH19 PreH4 PreH41 hone
  have hscan := scan_minIndex_adjacency_prefix_step PreH7 PreH42 hone
  subst src
  subst i
  Exists current_e l_edge_parent s s_after x_u x_v s_next
  entailer!


theorem proof_of_prim_entail_wit_18_2_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_18_2_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_18_2_boot
  right
  intro lf lt lw g src X n m current_e l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost_cur l_edge_parent_cur s s_after minIndex i min PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33
  change TT && emp 
|--
  EX current_e_2 : Int, EX s_2 : St, EX s_after_2 : St,
  “ (((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (n)))) = ((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (n))))) ” &&
  “ ((Znth current_e l_link (0 : Int)) = ((@Znth Int) (current_e_2) (l_link) ((0 : Int)))) ” &&
  “ ((0 : Int) <= current_e_2) ” &&
  “ (current_e_2 < (2 * m)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) ((0 : Int))) X) ” &&
  “ (selected_state_after_add g (0 : Int) (0 : Int) n s_2 s_after_2 l_from_new l_to_new ((@repeat_Z Int) ((-1)) (n)) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) ((@repeat_Z Int) ((0 : Int)) (n)) (0 : Int)) ” &&
  “ ((state_vertex_count (s_after_2)) = ((0 : Int) + 1)) ” &&
  “ (parent_edges_match_state g (0 : Int) s_after_2 ((@replace_Znth Int) ((Znth current_e l_to_new (0 : Int))) (current_e) (l_edge_parent_cur))) ” &&
  “ (scan_minIndex_adjacency_prefix_update g s_after_2 l_from_new l_first l_link l_to_new l_weight_new (0 : Int) (Znth current_e l_link (0 : Int)) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) ((@repeat_Z Int) ((-1)) (n)) ((@replace_Znth Int) ((Znth current_e l_to_new (0 : Int))) ((Znth current_e l_weight_new (0 : Int))) (l_lowcost_cur)) ((@replace_Znth Int) ((Znth current_e l_to_new (0 : Int))) (current_e) (l_edge_parent_cur))) ”
  &&  emp
  have hcut := current_scan_cut_of_unvisited PreH19 PreH21 PreH20 PreH29 PreH33 PreH7 PreH2
  have hone : scan_one_directed_edge_update g s_after l_to_new l_weight_new l_lowcost_cur l_edge_parent_cur current_e (replace_Znth (Znth current_e l_to_new 0) (Znth current_e l_weight_new 0) l_lowcost_cur) (replace_Znth (Znth current_e l_to_new 0) current_e l_edge_parent_cur) :=
    Or.inl ⟨hcut,PreH1,rfl,rfl⟩
  have hparents := scan_one_parent_edges_match_state PreH19 PreH4 PreH32 hone
  have hscan := scan_minIndex_adjacency_prefix_step PreH7 PreH33 hone
  subst src
  subst i
  subst minIndex
  subst l_lowcost
  subst l_visited
  subst l_edge_parent
  Exists current_e s s_after
  entailer!


theorem proof_of_prim_entail_wit_18_3_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_18_3_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_18_3_boot
  right
  intro lf lt lw g src X n m current_e l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost_cur l_edge_parent_cur s s_after minIndex i min PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32
  change TT && emp 
|--
  EX current_e_2 : Int, EX s_2 : St, EX s_after_2 : St,
  “ (((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (n)))) = ((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (n))))) ” &&
  “ ((Znth current_e l_link (0 : Int)) = ((@Znth Int) (current_e_2) (l_link) ((0 : Int)))) ” &&
  “ ((0 : Int) <= current_e_2) ” &&
  “ (current_e_2 < (2 * m)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) ((0 : Int))) X) ” &&
  “ (selected_state_after_add g (0 : Int) (0 : Int) n s_2 s_after_2 l_from_new l_to_new ((@repeat_Z Int) ((-1)) (n)) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) ((@repeat_Z Int) ((0 : Int)) (n)) (0 : Int)) ” &&
  “ ((state_vertex_count (s_after_2)) = ((0 : Int) + 1)) ” &&
  “ (parent_edges_match_state g (0 : Int) s_after_2 l_edge_parent_cur) ” &&
  “ (scan_minIndex_adjacency_prefix_update g s_after_2 l_from_new l_first l_link l_to_new l_weight_new (0 : Int) (Znth current_e l_link (0 : Int)) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) ((@repeat_Z Int) ((-1)) (n)) l_lowcost_cur l_edge_parent_cur) ”
  &&  emp
  have hgv := array_graph_vertex_in PreH18 ⟨PreH3,PreH2⟩
  have hv := ((selected_state_after_add_properties PreH19 PreH28).2 (Znth current_e l_to_new 0) hgv).mp PreH1
  have hone : scan_one_directed_edge_update g s_after l_to_new l_weight_new l_lowcost_cur l_edge_parent_cur current_e l_lowcost_cur l_edge_parent_cur :=
    Or.inr ⟨Or.inl (fun hcut => hcut.1 hv),rfl,rfl⟩
  have hscan := scan_minIndex_adjacency_prefix_step PreH6 PreH32 hone
  subst src
  subst i
  subst minIndex
  subst l_lowcost
  subst l_visited
  subst l_edge_parent
  Exists current_e s s_after
  entailer!


theorem proof_of_prim_entail_wit_18_4_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_18_4_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_18_4_boot
  right
  intro lf lt lw g src X n m current_e l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost_cur l_edge_parent_cur s s_after minIndex x_u x_v s_next i min PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41
  change TT && emp 
|--
  EX current_e_2 : Int, EX l_edge_parent_2 : (List Int), EX s_2 : St, EX s_after_2 : St, EX x_u_2 : Int, EX x_v_2 : Int, EX s_next_2 : St,
  “ ((Znth current_e l_link (0 : Int)) = ((@Znth Int) (current_e_2) (l_link) ((0 : Int)))) ” &&
  “ ((0 : Int) <= current_e_2) ” &&
  “ (current_e_2 < (2 * m)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) ((state_vertex_count (s)))) X) ” &&
  “ (parent_edges_match_state g (0 : Int) s l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s l_lowcost l_edge_parent_2 1000000000) ” &&
  “ (selected_parent_edge_is_min_cut_edge g s l_edge_parent_2 minIndex) ” &&
  “ (selected_parent_pair g s l_from_new l_to_new l_edge_parent_2 minIndex x_u_2 x_v_2) ” &&
  “ (selected_parent_add_to_mst g s s_next_2 l_from_new l_to_new l_edge_parent_2 minIndex) ” &&
  “ (visited_matches_state g s_next_2 ((@replace_Znth Int) (minIndex) (1) (l_visited))) ” &&
  “ ((state_vertex_count (s_next_2)) = ((state_vertex_count (s)) + 1)) ” &&
  “ (parent_edges_match_state g (0 : Int) s_next_2 l_edge_parent_2) ” &&
  “ (min_vertex_in_range g s n 1000000000 minIndex l_lowcost l_edge_parent_2) ” &&
  “ (selected_state_after_add g (0 : Int) (state_vertex_count (s)) n s s_after_2 l_from_new l_to_new l_edge_parent_2 l_lowcost l_visited minIndex) ” &&
  “ ((state_vertex_count (s_after_2)) = ((state_vertex_count (s)) + 1)) ” &&
  “ (parent_edges_match_state g (0 : Int) s_after_2 l_edge_parent_cur) ” &&
  “ (scan_minIndex_adjacency_prefix_update g s_after_2 l_from_new l_first l_link l_to_new l_weight_new minIndex (Znth current_e l_link (0 : Int)) l_lowcost l_edge_parent_2 l_lowcost_cur l_edge_parent_cur) ”
  &&  emp
  have hgv := array_graph_vertex_in PreH18 ⟨PreH3,PreH2⟩
  have hv := ((selected_state_after_add_properties PreH19 PreH37).2 (Znth current_e l_to_new 0) hgv).mp PreH1
  have hone : scan_one_directed_edge_update g s_after l_to_new l_weight_new l_lowcost_cur l_edge_parent_cur current_e l_lowcost_cur l_edge_parent_cur :=
    Or.inr ⟨Or.inl (fun hcut => hcut.1 hv),rfl,rfl⟩
  have hscan := scan_minIndex_adjacency_prefix_step PreH6 PreH41 hone
  subst src
  subst i
  Exists current_e l_edge_parent s s_after x_u x_v s_next
  entailer!


theorem proof_of_prim_entail_wit_18_5_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_18_5_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_18_5_boot
  right
  intro lf lt lw g src X n m current_e l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost_cur l_edge_parent_cur s s_after minIndex i min PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30
  change TT && emp 
|--
  EX current_e_2 : Int, EX s_2 : St, EX s_after_2 : St,
  “ (((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (n)))) = ((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (n))))) ” &&
  “ ((Znth current_e l_link (0 : Int)) = ((@Znth Int) (current_e_2) (l_link) ((0 : Int)))) ” &&
  “ ((0 : Int) <= current_e_2) ” &&
  “ (current_e_2 < (2 * m)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) ((0 : Int))) X) ” &&
  “ (selected_state_after_add g (0 : Int) (0 : Int) n s_2 s_after_2 l_from_new l_to_new ((@repeat_Z Int) ((-1)) (n)) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) ((@repeat_Z Int) ((0 : Int)) (n)) (0 : Int)) ” &&
  “ ((state_vertex_count (s_after_2)) = ((0 : Int) + 1)) ” &&
  “ (parent_edges_match_state g (0 : Int) s_after_2 l_edge_parent_cur) ” &&
  “ (scan_minIndex_adjacency_prefix_update g s_after_2 l_from_new l_first l_link l_to_new l_weight_new (0 : Int) (Znth current_e l_link (0 : Int)) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) ((@repeat_Z Int) ((-1)) (n)) l_lowcost_cur l_edge_parent_cur) ”
  &&  emp
  have hb := directed_array_graph_to_range PreH16 PreH18 PreH13 PreH14 ⟨PreH3,PreH2⟩
  omega


theorem proof_of_prim_entail_wit_18_6_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_18_6_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_18_6_boot
  right
  intro lf lt lw g src X n m current_e l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost_cur l_edge_parent_cur s s_after minIndex x_u x_v s_next i min PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39
  change TT && emp 
|--
  EX current_e_2 : Int, EX l_edge_parent_2 : (List Int), EX s_2 : St, EX s_after_2 : St, EX x_u_2 : Int, EX x_v_2 : Int, EX s_next_2 : St,
  “ ((Znth current_e l_link (0 : Int)) = ((@Znth Int) (current_e_2) (l_link) ((0 : Int)))) ” &&
  “ ((0 : Int) <= current_e_2) ” &&
  “ (current_e_2 < (2 * m)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) ((state_vertex_count (s)))) X) ” &&
  “ (parent_edges_match_state g (0 : Int) s l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s l_lowcost l_edge_parent_2 1000000000) ” &&
  “ (selected_parent_edge_is_min_cut_edge g s l_edge_parent_2 minIndex) ” &&
  “ (selected_parent_pair g s l_from_new l_to_new l_edge_parent_2 minIndex x_u_2 x_v_2) ” &&
  “ (selected_parent_add_to_mst g s s_next_2 l_from_new l_to_new l_edge_parent_2 minIndex) ” &&
  “ (visited_matches_state g s_next_2 ((@replace_Znth Int) (minIndex) (1) (l_visited))) ” &&
  “ ((state_vertex_count (s_next_2)) = ((state_vertex_count (s)) + 1)) ” &&
  “ (parent_edges_match_state g (0 : Int) s_next_2 l_edge_parent_2) ” &&
  “ (min_vertex_in_range g s n 1000000000 minIndex l_lowcost l_edge_parent_2) ” &&
  “ (selected_state_after_add g (0 : Int) (state_vertex_count (s)) n s s_after_2 l_from_new l_to_new l_edge_parent_2 l_lowcost l_visited minIndex) ” &&
  “ ((state_vertex_count (s_after_2)) = ((state_vertex_count (s)) + 1)) ” &&
  “ (parent_edges_match_state g (0 : Int) s_after_2 l_edge_parent_cur) ” &&
  “ (scan_minIndex_adjacency_prefix_update g s_after_2 l_from_new l_first l_link l_to_new l_weight_new minIndex (Znth current_e l_link (0 : Int)) l_lowcost l_edge_parent_2 l_lowcost_cur l_edge_parent_cur) ”
  &&  emp
  have hb := directed_array_graph_to_range PreH16 PreH18 PreH13 PreH14 ⟨PreH3,PreH2⟩
  omega


theorem proof_of_prim_entail_wit_18_7_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_18_7_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_18_7_boot
  right
  intro lf lt lw g src X n m current_e l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost_cur l_edge_parent_cur s s_after minIndex x_u x_v s_next i min PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40
  change TT && emp 
|--
  EX current_e_2 : Int, EX l_edge_parent_2 : (List Int), EX s_2 : St, EX s_after_2 : St, EX x_u_2 : Int, EX x_v_2 : Int, EX s_next_2 : St,
  “ ((Znth current_e l_link (0 : Int)) = ((@Znth Int) (current_e_2) (l_link) ((0 : Int)))) ” &&
  “ ((0 : Int) <= current_e_2) ” &&
  “ (current_e_2 < (2 * m)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) ((state_vertex_count (s)))) X) ” &&
  “ (parent_edges_match_state g (0 : Int) s l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s l_lowcost l_edge_parent_2 1000000000) ” &&
  “ (selected_parent_edge_is_min_cut_edge g s l_edge_parent_2 minIndex) ” &&
  “ (selected_parent_pair g s l_from_new l_to_new l_edge_parent_2 minIndex x_u_2 x_v_2) ” &&
  “ (selected_parent_add_to_mst g s s_next_2 l_from_new l_to_new l_edge_parent_2 minIndex) ” &&
  “ (visited_matches_state g s_next_2 ((@replace_Znth Int) (minIndex) (1) (l_visited))) ” &&
  “ ((state_vertex_count (s_next_2)) = ((state_vertex_count (s)) + 1)) ” &&
  “ (parent_edges_match_state g (0 : Int) s_next_2 l_edge_parent_2) ” &&
  “ (min_vertex_in_range g s n 1000000000 minIndex l_lowcost l_edge_parent_2) ” &&
  “ (selected_state_after_add g (0 : Int) (state_vertex_count (s)) n s s_after_2 l_from_new l_to_new l_edge_parent_2 l_lowcost l_visited minIndex) ” &&
  “ ((state_vertex_count (s_after_2)) = ((state_vertex_count (s)) + 1)) ” &&
  “ (parent_edges_match_state g (0 : Int) s_after_2 l_edge_parent_cur) ” &&
  “ (scan_minIndex_adjacency_prefix_update g s_after_2 l_from_new l_first l_link l_to_new l_weight_new minIndex (Znth current_e l_link (0 : Int)) l_lowcost l_edge_parent_2 l_lowcost_cur l_edge_parent_cur) ”
  &&  emp
  have hb := directed_array_graph_to_range PreH17 PreH19 PreH14 PreH15 ⟨PreH4,PreH3⟩
  omega


theorem proof_of_prim_entail_wit_18_8_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_18_8_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_18_8_boot
  right
  intro lf lt lw g src X n m current_e l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost_cur l_edge_parent_cur s s_after minIndex i min PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31
  change TT && emp 
|--
  EX current_e_2 : Int, EX s_2 : St, EX s_after_2 : St,
  “ (((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (n)))) = ((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (n))))) ” &&
  “ ((Znth current_e l_link (0 : Int)) = ((@Znth Int) (current_e_2) (l_link) ((0 : Int)))) ” &&
  “ ((0 : Int) <= current_e_2) ” &&
  “ (current_e_2 < (2 * m)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) ((0 : Int))) X) ” &&
  “ (selected_state_after_add g (0 : Int) (0 : Int) n s_2 s_after_2 l_from_new l_to_new ((@repeat_Z Int) ((-1)) (n)) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) ((@repeat_Z Int) ((0 : Int)) (n)) (0 : Int)) ” &&
  “ ((state_vertex_count (s_after_2)) = ((0 : Int) + 1)) ” &&
  “ (parent_edges_match_state g (0 : Int) s_after_2 l_edge_parent_cur) ” &&
  “ (scan_minIndex_adjacency_prefix_update g s_after_2 l_from_new l_first l_link l_to_new l_weight_new (0 : Int) (Znth current_e l_link (0 : Int)) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) ((@repeat_Z Int) ((-1)) (n)) l_lowcost_cur l_edge_parent_cur) ”
  &&  emp
  have hb := directed_array_graph_to_range PreH17 PreH19 PreH14 PreH15 ⟨PreH4,PreH3⟩
  omega


theorem proof_of_prim_entail_wit_18_9_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_18_9_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_18_9_boot
  right
  intro lf lt lw g src X n m current_e l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost_cur l_edge_parent_cur s s_after minIndex x_u x_v s_next i min PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42
  change TT && emp 
|--
  EX current_e_2 : Int, EX l_edge_parent_2 : (List Int), EX s_2 : St, EX s_after_2 : St, EX x_u_2 : Int, EX x_v_2 : Int, EX s_next_2 : St,
  “ ((Znth current_e l_link (0 : Int)) = ((@Znth Int) (current_e_2) (l_link) ((0 : Int)))) ” &&
  “ ((0 : Int) <= current_e_2) ” &&
  “ (current_e_2 < (2 * m)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) ((state_vertex_count (s)))) X) ” &&
  “ (parent_edges_match_state g (0 : Int) s l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s l_lowcost l_edge_parent_2 1000000000) ” &&
  “ (selected_parent_edge_is_min_cut_edge g s l_edge_parent_2 minIndex) ” &&
  “ (selected_parent_pair g s l_from_new l_to_new l_edge_parent_2 minIndex x_u_2 x_v_2) ” &&
  “ (selected_parent_add_to_mst g s s_next_2 l_from_new l_to_new l_edge_parent_2 minIndex) ” &&
  “ (visited_matches_state g s_next_2 ((@replace_Znth Int) (minIndex) (1) (l_visited))) ” &&
  “ ((state_vertex_count (s_next_2)) = ((state_vertex_count (s)) + 1)) ” &&
  “ (parent_edges_match_state g (0 : Int) s_next_2 l_edge_parent_2) ” &&
  “ (min_vertex_in_range g s n 1000000000 minIndex l_lowcost l_edge_parent_2) ” &&
  “ (selected_state_after_add g (0 : Int) (state_vertex_count (s)) n s s_after_2 l_from_new l_to_new l_edge_parent_2 l_lowcost l_visited minIndex) ” &&
  “ ((state_vertex_count (s_after_2)) = ((state_vertex_count (s)) + 1)) ” &&
  “ (parent_edges_match_state g (0 : Int) s_after_2 l_edge_parent_cur) ” &&
  “ (scan_minIndex_adjacency_prefix_update g s_after_2 l_from_new l_first l_link l_to_new l_weight_new minIndex (Znth current_e l_link (0 : Int)) l_lowcost l_edge_parent_2 l_lowcost_cur l_edge_parent_cur) ”
  &&  emp
  have hone : scan_one_directed_edge_update g s_after l_to_new l_weight_new l_lowcost_cur l_edge_parent_cur current_e l_lowcost_cur l_edge_parent_cur :=
    Or.inr ⟨Or.inr PreH1,rfl,rfl⟩
  have hscan := scan_minIndex_adjacency_prefix_step PreH7 PreH42 hone
  subst src
  subst i
  Exists current_e l_edge_parent s s_after x_u x_v s_next
  entailer!


theorem proof_of_prim_entail_wit_18_10_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_18_10_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_18_10_boot
  right
  intro lf lt lw g src X n m current_e l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost_cur l_edge_parent_cur s s_after minIndex i min PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33
  change TT && emp 
|--
  EX current_e_2 : Int, EX s_2 : St, EX s_after_2 : St,
  “ (((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (n)))) = ((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (n))))) ” &&
  “ ((Znth current_e l_link (0 : Int)) = ((@Znth Int) (current_e_2) (l_link) ((0 : Int)))) ” &&
  “ ((0 : Int) <= current_e_2) ” &&
  “ (current_e_2 < (2 * m)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) ((0 : Int))) X) ” &&
  “ (selected_state_after_add g (0 : Int) (0 : Int) n s_2 s_after_2 l_from_new l_to_new ((@repeat_Z Int) ((-1)) (n)) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) ((@repeat_Z Int) ((0 : Int)) (n)) (0 : Int)) ” &&
  “ ((state_vertex_count (s_after_2)) = ((0 : Int) + 1)) ” &&
  “ (parent_edges_match_state g (0 : Int) s_after_2 l_edge_parent_cur) ” &&
  “ (scan_minIndex_adjacency_prefix_update g s_after_2 l_from_new l_first l_link l_to_new l_weight_new (0 : Int) (Znth current_e l_link (0 : Int)) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) ((@repeat_Z Int) ((-1)) (n)) l_lowcost_cur l_edge_parent_cur) ”
  &&  emp
  have hone : scan_one_directed_edge_update g s_after l_to_new l_weight_new l_lowcost_cur l_edge_parent_cur current_e l_lowcost_cur l_edge_parent_cur :=
    Or.inr ⟨Or.inr PreH1,rfl,rfl⟩
  have hscan := scan_minIndex_adjacency_prefix_step PreH7 PreH33 hone
  subst src
  subst i
  subst minIndex
  subst l_lowcost
  subst l_visited
  subst l_edge_parent
  Exists current_e s s_after
  entailer!


theorem proof_of_prim_entail_wit_19_1_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_19_1_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_19_1_boot
  right
  intro lf lt lw g src X n m current_e l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost_next l_edge_parent_next s s_after minIndex cur_edge i min PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29
  change TT && emp 
|--
  EX s_2 : St, EX s_after_2 : St,
  “ (((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (n)))) = ((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (n))))) ” &&
  “ (selected_state_after_add g (0 : Int) (0 : Int) n s_2 s_after_2 l_from_new l_to_new ((@repeat_Z Int) ((-1)) (n)) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) ((@repeat_Z Int) ((0 : Int)) (n)) (0 : Int)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) ((0 : Int))) X) ” &&
  “ ((state_vertex_count (s_after_2)) = ((0 : Int) + 1)) ” &&
  “ (parent_edges_match_state g (0 : Int) s_after_2 l_edge_parent_next) ” &&
  “ (scan_minIndex_adjacency_prefix_update g s_after_2 l_from_new l_first l_link l_to_new l_weight_new (0 : Int) ((@Znth Int) (current_e) (l_link) ((0 : Int))) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) ((@repeat_Z Int) ((-1)) (n)) l_lowcost_next l_edge_parent_next) ”
  &&  emp
  subst src
  subst i
  subst cur_edge
  subst minIndex
  subst l_lowcost
  subst l_visited
  subst l_edge_parent
  Exists s s_after
  entailer!


theorem proof_of_prim_entail_wit_19_2_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_19_2_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_19_2_boot
  right
  intro lf lt lw g src X n m current_e l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost_next l_edge_parent_next s s_after minIndex cur_edge i x_u x_v s_next min PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38
  change TT && emp 
|--
  EX l_edge_parent_2 : (List Int), EX s_2 : St, EX s_after_2 : St, EX x_u_2 : Int, EX x_v_2 : Int, EX s_next_2 : St,
  “ (parent_edges_match_state g (0 : Int) s l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s l_lowcost l_edge_parent_2 1000000000) ” &&
  “ (selected_parent_edge_is_min_cut_edge g s l_edge_parent_2 minIndex) ” &&
  “ (selected_parent_pair g s l_from_new l_to_new l_edge_parent_2 minIndex x_u_2 x_v_2) ” &&
  “ (selected_parent_add_to_mst g s s_next_2 l_from_new l_to_new l_edge_parent_2 minIndex) ” &&
  “ (visited_matches_state g s_next_2 ((@replace_Znth Int) (minIndex) (1) (l_visited))) ” &&
  “ ((state_vertex_count (s_next_2)) = ((state_vertex_count (s)) + 1)) ” &&
  “ (parent_edges_match_state g (0 : Int) s_next_2 l_edge_parent_2) ” &&
  “ (min_vertex_in_range g s n 1000000000 minIndex l_lowcost l_edge_parent_2) ” &&
  “ (selected_state_after_add g (0 : Int) (state_vertex_count (s)) n s s_after_2 l_from_new l_to_new l_edge_parent_2 l_lowcost l_visited minIndex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) ((state_vertex_count (s)))) X) ” &&
  “ ((state_vertex_count (s_after_2)) = ((state_vertex_count (s)) + 1)) ” &&
  “ (parent_edges_match_state g (0 : Int) s_after_2 l_edge_parent_next) ” &&
  “ (scan_minIndex_adjacency_prefix_update g s_after_2 l_from_new l_first l_link l_to_new l_weight_new minIndex ((@Znth Int) (current_e) (l_link) ((0 : Int))) l_lowcost l_edge_parent_2 l_lowcost_next l_edge_parent_next) ”
  &&  emp
  subst src
  subst i
  subst cur_edge
  Exists l_edge_parent s s_after x_u x_v s_next
  entailer!


theorem proof_of_prim_entail_wit_19_3_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_19_3_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_19_3_boot
  right
  intro lf lt lw g src X n m current_e l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost_cur l_edge_parent_cur s s_after minIndex i min PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28
  change TT && emp 
|--
  EX s_2 : St, EX s_after_2 : St,
  “ (((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (n)))) = ((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (n))))) ” &&
  “ (selected_state_after_add g (0 : Int) (0 : Int) n s_2 s_after_2 l_from_new l_to_new ((@repeat_Z Int) ((-1)) (n)) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) ((@repeat_Z Int) ((0 : Int)) (n)) (0 : Int)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) ((0 : Int))) X) ” &&
  “ ((state_vertex_count (s_after_2)) = ((0 : Int) + 1)) ” &&
  “ (parent_edges_match_state g (0 : Int) s_after_2 l_edge_parent_cur) ” &&
  “ (scan_minIndex_adjacency_prefix_update g s_after_2 l_from_new l_first l_link l_to_new l_weight_new (0 : Int) (-1) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) ((@repeat_Z Int) ((-1)) (n)) l_lowcost_cur l_edge_parent_cur) ”
  &&  emp
  have hin := scan_minIndex_adjacency_prefix_current_in PreH2 PreH28
  have hb := ((vertex_directed_edges_In g l_from_new minIndex current_e).mp hin).1
  rw [array_graph_edge_count PreH14] at hb
  omega


theorem proof_of_prim_entail_wit_19_4_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_19_4_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_19_4_boot
  right
  intro lf lt lw g src X n m current_e l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost_cur l_edge_parent_cur s s_after minIndex x_u x_v s_next i min PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37
  change TT && emp 
|--
  EX l_edge_parent_2 : (List Int), EX s_2 : St, EX s_after_2 : St, EX x_u_2 : Int, EX x_v_2 : Int, EX s_next_2 : St,
  “ (parent_edges_match_state g (0 : Int) s l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s l_lowcost l_edge_parent_2 1000000000) ” &&
  “ (selected_parent_edge_is_min_cut_edge g s l_edge_parent_2 minIndex) ” &&
  “ (selected_parent_pair g s l_from_new l_to_new l_edge_parent_2 minIndex x_u_2 x_v_2) ” &&
  “ (selected_parent_add_to_mst g s s_next_2 l_from_new l_to_new l_edge_parent_2 minIndex) ” &&
  “ (visited_matches_state g s_next_2 ((@replace_Znth Int) (minIndex) (1) (l_visited))) ” &&
  “ ((state_vertex_count (s_next_2)) = ((state_vertex_count (s)) + 1)) ” &&
  “ (parent_edges_match_state g (0 : Int) s_next_2 l_edge_parent_2) ” &&
  “ (min_vertex_in_range g s n 1000000000 minIndex l_lowcost l_edge_parent_2) ” &&
  “ (selected_state_after_add g (0 : Int) (state_vertex_count (s)) n s s_after_2 l_from_new l_to_new l_edge_parent_2 l_lowcost l_visited minIndex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) ((state_vertex_count (s)))) X) ” &&
  “ ((state_vertex_count (s_after_2)) = ((state_vertex_count (s)) + 1)) ” &&
  “ (parent_edges_match_state g (0 : Int) s_after_2 l_edge_parent_cur) ” &&
  “ (scan_minIndex_adjacency_prefix_update g s_after_2 l_from_new l_first l_link l_to_new l_weight_new minIndex (-1) l_lowcost l_edge_parent_2 l_lowcost_cur l_edge_parent_cur) ”
  &&  emp
  have hin := scan_minIndex_adjacency_prefix_current_in PreH2 PreH37
  have hb := ((vertex_directed_edges_In g l_from_new minIndex current_e).mp hin).1
  rw [array_graph_edge_count PreH14] at hb
  omega


theorem proof_of_prim_entail_wit_19_5_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_19_5_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_19_5_boot
  right
  intro lf lt lw g src X n m current_e l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost_cur l_edge_parent_cur s s_after minIndex x_u x_v s_next i min PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38
  change TT && emp 
|--
  EX l_edge_parent_2 : (List Int), EX s_2 : St, EX s_after_2 : St, EX x_u_2 : Int, EX x_v_2 : Int, EX s_next_2 : St,
  “ (parent_edges_match_state g (0 : Int) s l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s l_lowcost l_edge_parent_2 1000000000) ” &&
  “ (selected_parent_edge_is_min_cut_edge g s l_edge_parent_2 minIndex) ” &&
  “ (selected_parent_pair g s l_from_new l_to_new l_edge_parent_2 minIndex x_u_2 x_v_2) ” &&
  “ (selected_parent_add_to_mst g s s_next_2 l_from_new l_to_new l_edge_parent_2 minIndex) ” &&
  “ (visited_matches_state g s_next_2 ((@replace_Znth Int) (minIndex) (1) (l_visited))) ” &&
  “ ((state_vertex_count (s_next_2)) = ((state_vertex_count (s)) + 1)) ” &&
  “ (parent_edges_match_state g (0 : Int) s_next_2 l_edge_parent_2) ” &&
  “ (min_vertex_in_range g s n 1000000000 minIndex l_lowcost l_edge_parent_2) ” &&
  “ (selected_state_after_add g (0 : Int) (state_vertex_count (s)) n s s_after_2 l_from_new l_to_new l_edge_parent_2 l_lowcost l_visited minIndex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) ((state_vertex_count (s)))) X) ” &&
  “ ((state_vertex_count (s_after_2)) = ((state_vertex_count (s)) + 1)) ” &&
  “ (parent_edges_match_state g (0 : Int) s_after_2 l_edge_parent_cur) ” &&
  “ (scan_minIndex_adjacency_prefix_update g s_after_2 l_from_new l_first l_link l_to_new l_weight_new minIndex (-1) l_lowcost l_edge_parent_2 l_lowcost_cur l_edge_parent_cur) ”
  &&  emp
  have hin := scan_minIndex_adjacency_prefix_current_in PreH3 PreH38
  have hb := ((vertex_directed_edges_In g l_from_new minIndex current_e).mp hin).1
  rw [array_graph_edge_count PreH15] at hb
  omega


theorem proof_of_prim_entail_wit_19_6_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_19_6_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_19_6_boot
  right
  intro lf lt lw g src X n m current_e l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost_cur l_edge_parent_cur s s_after minIndex i min PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29
  change TT && emp 
|--
  EX s_2 : St, EX s_after_2 : St,
  “ (((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (n)))) = ((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (n))))) ” &&
  “ (selected_state_after_add g (0 : Int) (0 : Int) n s_2 s_after_2 l_from_new l_to_new ((@repeat_Z Int) ((-1)) (n)) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) ((@repeat_Z Int) ((0 : Int)) (n)) (0 : Int)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) ((0 : Int))) X) ” &&
  “ ((state_vertex_count (s_after_2)) = ((0 : Int) + 1)) ” &&
  “ (parent_edges_match_state g (0 : Int) s_after_2 l_edge_parent_cur) ” &&
  “ (scan_minIndex_adjacency_prefix_update g s_after_2 l_from_new l_first l_link l_to_new l_weight_new (0 : Int) (-1) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) ((@repeat_Z Int) ((-1)) (n)) l_lowcost_cur l_edge_parent_cur) ”
  &&  emp
  have hin := scan_minIndex_adjacency_prefix_current_in PreH3 PreH29
  have hb := ((vertex_directed_edges_In g l_from_new minIndex current_e).mp hin).1
  rw [array_graph_edge_count PreH15] at hb
  omega


theorem proof_of_prim_entail_wit_20_1_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_20_1_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_20_1_boot
  right
  intro lf lt lw g src X n m current_e l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost_cur l_edge_parent_cur s s_after minIndex x_u x_v s_next i min PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36
  change TT && emp 
|--
  EX l_edge_parent_2 : (List Int), EX s_2 : St, EX s_after_2 : St, EX x_u_2 : Int, EX x_v_2 : Int, EX s_next_2 : St,
  “ ((0 : Int) <= (state_vertex_count (s))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) ((state_vertex_count (s)))) X) ” &&
  “ (parent_edges_match_state g (0 : Int) s l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s l_lowcost l_edge_parent_2 1000000000) ” &&
  “ (selected_parent_edge_is_min_cut_edge g s l_edge_parent_2 minIndex) ” &&
  “ (selected_parent_pair g s l_from_new l_to_new l_edge_parent_2 minIndex x_u_2 x_v_2) ” &&
  “ (selected_parent_add_to_mst g s s_next_2 l_from_new l_to_new l_edge_parent_2 minIndex) ” &&
  “ (visited_matches_state g s_next_2 ((@replace_Znth Int) (minIndex) (1) (l_visited))) ” &&
  “ ((state_vertex_count (s_next_2)) = ((state_vertex_count (s)) + 1)) ” &&
  “ (parent_edges_match_state g (0 : Int) s_next_2 l_edge_parent_2) ” &&
  “ (min_vertex_in_range g s n 1000000000 minIndex l_lowcost l_edge_parent_2) ” &&
  “ (selected_state_after_add g (0 : Int) (state_vertex_count (s)) n s s_after_2 l_from_new l_to_new l_edge_parent_2 l_lowcost l_visited minIndex) ” &&
  “ ((state_vertex_count (s_after_2)) = ((state_vertex_count (s)) + 1)) ” &&
  “ (parent_edges_match_state g (0 : Int) s_after_2 l_edge_parent_cur) ” &&
  “ (scan_minIndex_adjacency_prefix_update g s_after_2 l_from_new l_first l_link l_to_new l_weight_new minIndex (-1) l_lowcost l_edge_parent_2 l_lowcost_cur l_edge_parent_cur) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) (minIndex) (1) (l_visited))) ” &&
  “ (parent_edges_match_state g (0 : Int) s_after_2 l_edge_parent_cur) ” &&
  “ (lowcost_parent_match g s_after_2 l_lowcost_cur l_edge_parent_cur 1000000000) ”
  &&  emp
  have hprop := selected_state_after_add_properties PreH14 PreH32
  have hscan := scan_minIndex_adjacency_prefix_finish (PreH1 ▸ PreH36)
  have hlow := scan_selected_state_lowcost PreH13 PreH15 PreH14 PreH10 PreH11 PreH12 PreH32 hscan
  rw [PreH6] at PreH22 PreH30 PreH32 PreH35
  rw [← PreH21] at PreH29 PreH32 PreH33 PreH34
  rw [PreH1] at PreH36
  Exists l_edge_parent s s_after x_u x_v s_next
  entailer!


theorem proof_of_prim_entail_wit_20_2_boot : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_20_2_boot := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_20_2_boot
  right
  intro lf lt lw g src X n m current_e l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost_cur l_edge_parent_cur s s_after minIndex i min PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27
  change TT && emp 
|--
  EX s_2 : St, EX s_after_2 : St,
  “ (((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (n)))) = ((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (n))))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < n) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_after_2)) (Prim2_loop (g) ((0 : Int))) X) ” &&
  “ (selected_state_after_add g (0 : Int) (0 : Int) n s_2 s_after_2 l_from_new l_to_new ((@repeat_Z Int) ((-1)) (n)) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) ((@repeat_Z Int) ((0 : Int)) (n)) (0 : Int)) ” &&
  “ ((state_vertex_count (s_after_2)) = ((0 : Int) + 1)) ” &&
  “ (parent_edges_match_state g (0 : Int) s_after_2 l_edge_parent_cur) ” &&
  “ (scan_minIndex_adjacency_prefix_update g s_after_2 l_from_new l_first l_link l_to_new l_weight_new (0 : Int) (-1) ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (((@repeat_Z Int) (1000000000) (n)))) ((@repeat_Z Int) ((-1)) (n)) l_lowcost_cur l_edge_parent_cur) ” &&
  “ (growing_subgraph_state g s_after_2) ” &&
  “ (visited_matches_state g s_after_2 ((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (n))))) ” &&
  “ (parent_edges_match_state g (0 : Int) s_after_2 l_edge_parent_cur) ” &&
  “ (lowcost_parent_match g s_after_2 l_lowcost_cur l_edge_parent_cur 1000000000) ”
  &&  emp
  have hprop := selected_state_after_add_properties PreH14 PreH23
  have hscan := scan_minIndex_adjacency_prefix_finish (PreH1 ▸ PreH27)
  have hlow := scan_selected_state_lowcost PreH13 PreH15 PreH14 PreH10 PreH11 PreH12 PreH23 hscan
  rw [PreH6,PreH17,PreH19,PreH20,PreH21,PreH22] at PreH23
  rw [PreH17] at PreH24 PreH25
  rw [PreH6] at PreH26
  rw [PreH1,PreH19,PreH20,PreH22] at PreH27
  rw [PreH19,PreH21] at hprop
  Exists s s_after
  entailer!


theorem proof_of_prim_entail_wit_21_1_running : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_21_1_running := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_21_1_running
  right
  intro lf lt lw g src X n m l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost_next l_edge_parent_next s s_after i minIndex cur_edge min l_first_2 l_link_2 l_from_new_2 l_to_new_2 l_weight_new_2 l_lowcost_2 l_visited_2 l_edge_parent_2 s_2 i_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54
  change TT && emp 
|--
  EX s_3 : St,
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_2)) (Prim2_loop (g) (((state_vertex_count (s_2)) - 1))) X) ” &&
  “ (parent_edges_match_state g (0 : Int) s_2 l_edge_parent_2) ” &&
  “ (((state_vertex_count (s_2)) < n) -> (candidate_vertex_exists_in_range n g s_2 l_lowcost_2 l_edge_parent_2 1000000000)) ” &&
  “ (min_vertex_in_range g s_2 (0 : Int) 1000000000 (-1) l_lowcost_2 l_edge_parent_2) ” &&
  “ (((-1) = (-1)) -> (1000000000 = 1000000000)) ” &&
  “ (((-1) ≠ (-1)) -> (1000000000 = ((@Znth Int) ((-1)) (l_lowcost_2) ((0 : Int))))) ” &&
  “ (((-1) ≠ (-1)) -> (((0 : Int) <= (-1)) ∧ ((-1) < (0 : Int)))) ”
  &&  emp
  have hm := min_vertex_in_range_empty g s_2 1000000000 l_lowcost_2 l_edge_parent_2
  rw [PreH6] at PreH19
  rw [← PreH18] at PreH21 PreH22
  Exists s_2
  entailer!


theorem proof_of_prim_entail_wit_21_2_running : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_21_2_running := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_21_2_running
  right
  intro lf lt lw g src X n m l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost_next l_edge_parent_next s s_after i minIndex cur_edge x_u x_v s_next min l_first_2 l_link_2 l_from_new_2 l_to_new_2 l_weight_new_2 l_lowcost_2 l_visited_2 l_edge_parent_2 s_2 i_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63
  change TT && emp 
|--
  EX s_3 : St,
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_2)) (Prim2_loop (g) (((state_vertex_count (s_2)) - 1))) X) ” &&
  “ (parent_edges_match_state g (0 : Int) s_2 l_edge_parent_2) ” &&
  “ (((state_vertex_count (s_2)) < n) -> (candidate_vertex_exists_in_range n g s_2 l_lowcost_2 l_edge_parent_2 1000000000)) ” &&
  “ (min_vertex_in_range g s_2 (0 : Int) 1000000000 (-1) l_lowcost_2 l_edge_parent_2) ” &&
  “ (((-1) = (-1)) -> (1000000000 = 1000000000)) ” &&
  “ (((-1) ≠ (-1)) -> (1000000000 = ((@Znth Int) ((-1)) (l_lowcost_2) ((0 : Int))))) ” &&
  “ (((-1) ≠ (-1)) -> (((0 : Int) <= (-1)) ∧ ((-1) < (0 : Int)))) ”
  &&  emp
  have hm := min_vertex_in_range_empty g s_2 1000000000 l_lowcost_2 l_edge_parent_2
  rw [PreH6] at PreH19
  rw [← PreH18] at PreH21 PreH22
  Exists s_2
  entailer!


theorem proof_of_prim_entail_wit_22_1_running : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_22_1_running := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_22_1_running
  right
  intro lf lt lw g src X n m l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost_next l_edge_parent_next s s_after i minIndex cur_edge min PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33
  change TT && emp 
|--
  EX s_2 : St,
  “ (1 <= ((0 : Int) + 1)) ” &&
  “ (((0 : Int) + 1) <= n) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 ((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (n))))) ” &&
  “ ((state_vertex_count (s_2)) = ((0 : Int) + 1)) ” &&
  “ (parent_edges_match_state g (0 : Int) s_2 l_edge_parent_next) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost_next l_edge_parent_next 1000000000) ” &&
  “ ((((0 : Int) + 1) < n) -> (candidate_vertex_exists_in_range n g s_2 l_lowcost_next l_edge_parent_next 1000000000)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_2)) (Prim2_loop (g) ((((0 : Int) + 1) - 1))) X) ”
  &&  emp
  have hc : i+1 < n → candidate_vertex_exists_in_range n g s_after l_lowcost_next l_edge_parent_next 1000000000 := by
    intro hb
    exact unfinished_connected_state_has_candidate_vertex_by_count PreH15 PreH16.prim_connected PreH30
      ⟨src,PreH28.1⟩ (by rw [PreH27]; exact hb) PreH33
  subst src
  subst i
  subst minIndex
  subst l_visited
  Exists s_after
  simp only [Int.add_sub_cancel]
  entailer!


theorem proof_of_prim_entail_wit_22_2_running : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_22_2_running := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_22_2_running
  right
  intro lf lt lw g src X n m l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost_next l_edge_parent_next s s_after i minIndex cur_edge x_u x_v s_next min PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42
  change TT && emp 
|--
  EX s_2 : St,
  “ (1 <= ((state_vertex_count (s)) + 1)) ” &&
  “ (((state_vertex_count (s)) + 1) <= n) ” &&
  “ (growing_subgraph_state g s_2) ” &&
  “ (visited_matches_state g s_2 ((@replace_Znth Int) (minIndex) (1) (l_visited))) ” &&
  “ ((state_vertex_count (s_2)) = ((state_vertex_count (s)) + 1)) ” &&
  “ (parent_edges_match_state g (0 : Int) s_2 l_edge_parent_next) ” &&
  “ (lowcost_parent_match g s_2 l_lowcost_next l_edge_parent_next 1000000000) ” &&
  “ ((((state_vertex_count (s)) + 1) < n) -> (candidate_vertex_exists_in_range n g s_2 l_lowcost_next l_edge_parent_next 1000000000)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_2)) (Prim2_loop (g) ((((state_vertex_count (s)) + 1) - 1))) X) ”
  &&  emp
  have hc : i+1 < n → candidate_vertex_exists_in_range n g s_after l_lowcost_next l_edge_parent_next 1000000000 := by
    intro hb
    exact unfinished_connected_state_has_candidate_vertex_by_count PreH15 PreH16.prim_connected PreH39
      ⟨src,PreH37.1⟩ (by rw [PreH36]; exact hb) PreH42
  subst src
  subst i
  Exists s_after
  simp only [Int.add_sub_cancel]
  entailer!


theorem proof_of_prim_entail_wit_23_1_running : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_23_1_running := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_23_1_running
  right
  intro lf lt lw g src X n m l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost_next l_edge_parent_next s s_after i minIndex cur_edge min l_first_2 l_link_2 l_from_new_2 l_to_new_2 l_weight_new_2 l_lowcost_2 l_visited_2 l_edge_parent_2 s_2 i_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54
  change TT && emp 
|--
  EX s_3 : St, EX rg : G,
  “ (1 <= 1) ” &&
  “ (1 <= n) ” &&
  “ ((0 : Int) <= (n - 1)) ” &&
  “ ((0 : Int) = (1 - 1)) ” &&
  “ (growing_subgraph_state g s_3) ” &&
  “ (visited_matches_state g s_3 l_visited_2) ” &&
  “ ((state_vertex_count (s_3)) = n) ” &&
  “ (parent_edges_match_state g (0 : Int) s_3 l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s_3 l_lowcost_2 l_edge_parent_2 1000000000) ” &&
  “ (prim_state_graph_matches rg s_3) ” &&
  “ (prim_result_graph_matches_array_prefix n (0 : Int) (@List.nil Int) (@List.nil Int) (@List.nil Int) g rg l_edge_parent_2 l_from_new_2 l_to_new_2 l_weight_new_2) ” &&
  “ forall (v : Int), (((1 <= v) ∧ (v < n)) -> (((0 : Int) <= ((@Znth Int) (v) (l_edge_parent_2) ((0 : Int)))) ∧ (((@Znth Int) (v) (l_edge_parent_2) ((0 : Int))) < (2 * m)))) ” &&
  “ ((1 < n) -> (((0 : Int) <= ((@Znth Int) (1) (l_edge_parent_2) ((0 : Int)))) ∧ (((@Znth Int) (1) (l_edge_parent_2) ((0 : Int))) < (2 * m)))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_3)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  emp
  have hi : i_2 = n := by omega
  have hc : state_vertex_count s_2 = n := PreH18.trans hi
  rw [PreH6] at PreH19
  have hbounds := parent_edges_match_state_all_range PreH12 PreH16 hc PreH19
  have hpre := result_prefix_empty n g s_2.graph_in_state l_edge_parent_2 l_from_new_2 l_to_new_2 l_weight_new_2 (by omega)
  have hmatch : prim_state_graph_matches s_2.graph_in_state s_2 := rfl
  have hsafe := Prim2_loop_finish PreH13.prim_graph_valid PreH12 PreH1 PreH8 PreH22
  Exists s_2 s_2.graph_in_state
  entailer!


theorem proof_of_prim_entail_wit_23_2_running : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_23_2_running := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_23_2_running
  right
  intro lf lt lw g src X n m l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost_next l_edge_parent_next s s_after i minIndex cur_edge x_u x_v s_next min l_first_2 l_link_2 l_from_new_2 l_to_new_2 l_weight_new_2 l_lowcost_2 l_visited_2 l_edge_parent_2 s_2 i_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63
  change TT && emp 
|--
  EX s_3 : St, EX rg : G,
  “ (1 <= 1) ” &&
  “ (1 <= n) ” &&
  “ ((0 : Int) <= (n - 1)) ” &&
  “ ((0 : Int) = (1 - 1)) ” &&
  “ (growing_subgraph_state g s_3) ” &&
  “ (visited_matches_state g s_3 l_visited_2) ” &&
  “ ((state_vertex_count (s_3)) = n) ” &&
  “ (parent_edges_match_state g (0 : Int) s_3 l_edge_parent_2) ” &&
  “ (lowcost_parent_match g s_3 l_lowcost_2 l_edge_parent_2 1000000000) ” &&
  “ (prim_state_graph_matches rg s_3) ” &&
  “ (prim_result_graph_matches_array_prefix n (0 : Int) (@List.nil Int) (@List.nil Int) (@List.nil Int) g rg l_edge_parent_2 l_from_new_2 l_to_new_2 l_weight_new_2) ” &&
  “ forall (v : Int), (((1 <= v) ∧ (v < n)) -> (((0 : Int) <= ((@Znth Int) (v) (l_edge_parent_2) ((0 : Int)))) ∧ (((@Znth Int) (v) (l_edge_parent_2) ((0 : Int))) < (2 * m)))) ” &&
  “ ((1 < n) -> (((0 : Int) <= ((@Znth Int) (1) (l_edge_parent_2) ((0 : Int)))) ∧ (((@Znth Int) (1) (l_edge_parent_2) ((0 : Int))) < (2 * m)))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_is (s_3)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ”
  &&  emp
  have hi : i_2 = n := by omega
  have hc : state_vertex_count s_2 = n := PreH18.trans hi
  rw [PreH6] at PreH19
  have hbounds := parent_edges_match_state_all_range PreH12 PreH16 hc PreH19
  have hpre := result_prefix_empty n g s_2.graph_in_state l_edge_parent_2 l_from_new_2 l_to_new_2 l_weight_new_2 (by omega)
  have hmatch : prim_state_graph_matches s_2.graph_in_state s_2 := rfl
  have hsafe := Prim2_loop_finish PreH13.prim_graph_valid PreH12 PreH1 PreH8 PreH22
  Exists s_2 s_2.graph_in_state
  entailer!


theorem proof_of_prim_entail_wit_24_running : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_24_running := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_entail_wit_24_running
  right
  intro lf lt lw g src X n m l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_out_u l_out_v l_out_wt s rg i mst_idx PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31
  change TT && emp 
|--
  EX s_2 : St, EX rg_2 : G,
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= (state_vertex_count (s))) ” &&
  “ (((i - 1) + 1) <= ((state_vertex_count (s)) - 1)) ” &&
  “ (((i - 1) + 1) = ((i + 1) - 1)) ” &&
  “ (parent_edges_match_state g (0 : Int) s l_edge_parent) ” &&
  “ (prim_state_graph_matches rg_2 s) ” &&
  “ (prim_result_graph_matches_array_prefix (state_vertex_count (s)) ((i - 1) + 1) (l_out_u ++ ((Znth (Znth i l_edge_parent (0 : Int)) l_from_new (0 : Int)) :: (@List.nil Int))) (l_out_v ++ ((Znth (Znth i l_edge_parent (0 : Int)) l_to_new (0 : Int)) :: (@List.nil Int))) (l_out_wt ++ ((Znth (Znth i l_edge_parent (0 : Int)) l_weight_new (0 : Int)) :: (@List.nil Int))) g rg_2 l_edge_parent l_from_new l_to_new l_weight_new) ” &&
  “ (((i + 1) < (state_vertex_count (s))) -> (((0 : Int) <= ((@Znth Int) ((i + 1)) (l_edge_parent) ((0 : Int)))) ∧ (((@Znth Int) ((i + 1)) (l_edge_parent) ((0 : Int))) < (2 * m)))) ”
  &&  emp
  rw [PreH10] at PreH25
  change s.graph_in_state = rg at PreH27
  rw [← PreH27,PreH14] at PreH28
  have hp := result_prefix_snoc PreH18 PreH19.prim_graph_valid PreH22 PreH24 PreH20 PreH25 ⟨PreH11,PreH5⟩ PreH28
  have hmatch : prim_state_graph_matches s.graph_in_state s := rfl
  rw [← PreH24] at hp PreH29
  have hn : i+1 < state_vertex_count s → 0 ≤ Znth (i+1) l_edge_parent 0 ∧ Znth (i+1) l_edge_parent 0 < 2*m := by
    intro h
    exact PreH29 (i+1) ⟨by omega,h⟩
  Exists s s.graph_in_state
  simp only [Int.sub_add_cancel]
  entailer!


theorem proof_of_prim_return_wit_1_running : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_return_wit_1_running := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_return_wit_1_running
  right
  intro lf lt lw g src X n m l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_out_u l_out_v l_out_wt s rg i mst_idx from_new to_new weight_new first link lowcost visited edge_parent retval PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28
  change (naive_C_Rules.IntArray.full from_new (2 * m) l_from_new)
  ** (naive_C_Rules.IntArray.full to_new (2 * m) l_to_new)
  ** (naive_C_Rules.IntArray.full weight_new (2 * m) l_weight_new)
  ** (naive_C_Rules.IntArray.full first n l_first)
  ** (naive_C_Rules.IntArray.full link (2 * m) l_link)
  ** (naive_C_Rules.IntArray.full lowcost n l_lowcost)
  ** (naive_C_Rules.IntArray.full visited n l_visited)
  ** (naive_C_Rules.IntArray.full edge_parent n l_edge_parent)
|--
  EX rg_2 : G, EX r_from_new : Int, EX r_to_new : Int, EX r_weight_new : Int, EX r_first : Int, EX r_link : Int, EX r_lowcost : Int, EX r_visited : Int, EX r_edge_parent : Int, EX l_from_new_ret : (List Int), EX l_to_new_ret : (List Int), EX l_weight_new_ret : (List Int), EX l_first_ret : (List Int), EX l_link_ret : (List Int), EX l_lowcost_ret : (List Int), EX l_visited_ret : (List Int), EX l_edge_parent_ret : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (prim_result_graph_matches_array n l_out_u l_out_v l_out_wt g rg_2) ”
  &&  (naive_C_Rules.IntArray.full r_from_new (2 * m) l_from_new_ret)
  ** (naive_C_Rules.IntArray.full r_to_new (2 * m) l_to_new_ret)
  ** (naive_C_Rules.IntArray.full r_weight_new (2 * m) l_weight_new_ret)
  ** (naive_C_Rules.IntArray.full r_first n l_first_ret)
  ** (naive_C_Rules.IntArray.full r_link (2 * m) l_link_ret)
  ** (naive_C_Rules.IntArray.full r_lowcost n l_lowcost_ret)
  ** (naive_C_Rules.IntArray.full r_visited n l_visited_ret)
  ** (naive_C_Rules.IntArray.full r_edge_parent n l_edge_parent_ret)
  have hi : i = n := by omega
  have hm : mst_idx = n-1 := by omega
  change s.graph_in_state = rg at PreH24
  rw [PreH7] at PreH22
  rw [← PreH24,hm] at PreH25
  have hp := result_full_of_prefix PreH15 PreH19 PreH21 PreH22 PreH25
  have hsafe : safeExec (prim_state_graph_matches s.graph_in_state) (MonadLib.StateRelMonad.ret ()) X := by
    obtain ⟨st,he,hh⟩ := PreH28
    change st=s at he
    subst st
    exact ⟨s,rfl,hh⟩
  Exists s.graph_in_state from_new to_new weight_new first link lowcost visited edge_parent
    l_from_new l_to_new l_weight_new l_first l_link l_lowcost l_visited l_edge_parent
  entailer!


theorem proof_of_prim_low_level_spec_entail_high_level_spec : SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_low_level_spec_entail_high_level_spec := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_goal.prim_low_level_spec_entail_high_level_spec
  intro lf lt lw g src X from_arr to_arr weight_arr n m
  pureIntros
  Exists lf lt lw g src X
  entailer!
  apply Automation.allp_right_rule
  intro retval
  apply Automation.apply_sepcon_adjoint_rule
  Intros rf rt rw rg fn tn wn first link lc visited ep fnl tnl wnl firstl linkl lcl visitedl epl
  Intros ru rv rwt
  pureIntros
  Exists rf rt rw rg fn tn wn first link lc visited ep fnl tnl wnl firstl linkl lcl visitedl epl
  Exists ru rv rwt
  entailer!

end SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_proof_manual
