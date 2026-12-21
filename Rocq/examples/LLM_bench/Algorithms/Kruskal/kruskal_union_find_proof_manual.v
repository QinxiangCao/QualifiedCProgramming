From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Algorithms.Kruskal Require Import kruskal_union_find_c_program kruskal_union_find_goal.
From SimpleC.EE.LLM_bench.Algorithms.Kruskal Require Import kruskal_union_find_proof_auto.
Import naive_C_Rules.
From MonadLib Require Export MonadLib.
From MonadLib.StateRelMonad Require Export StateRelMonad.
Export MonadNotation.
Local Open Scope monad.
From AUXLib Require Import relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
Local Open Scope monad.
Require Import SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_lib.
Require Import ListLib.Base.Positional.
From SumLib Require Import ZRange.
Local Open Scope sac.

Lemma proof_of_swap_edge_entail_wit_1_split_goal_spatial : swap_edge_entail_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  sep_apply_l_atomic (IntArray.full_split_to_seg u j n l_u).
  - dump_pre_spatial; lia.
  - sep_apply_l_atomic (IntArray.full_split_to_seg v j n l_v).
    + dump_pre_spatial; lia.
    + sep_apply_l_atomic (IntArray.full_split_to_seg w j n l_w).
      * dump_pre_spatial; lia.
      * cancel.
Qed.

Lemma proof_of_swap_edge_entail_wit_1 : swap_edge_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_swap_edge_entail_wit_1_split_goal_spatial.
Qed. 

Lemma proof_of_swap_edge_entail_wit_2_split_goal_spatial : swap_edge_entail_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  sep_apply_l_atomic (IntArray.full_split_to_seg u i n l_u).
  - dump_pre_spatial; lia.
  - sep_apply_l_atomic (IntArray.full_split_to_seg v i n l_v).
    + dump_pre_spatial; lia.
    + sep_apply_l_atomic (IntArray.full_split_to_seg w i n l_w).
      * dump_pre_spatial; lia.
      * cancel.
Qed.

Lemma proof_of_swap_edge_entail_wit_2 : swap_edge_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_swap_edge_entail_wit_2_split_goal_spatial.
Qed. 

Lemma proof_of_swap_edge_return_wit_1_split_goal_spatial : swap_edge_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (Hmerge : forall (l : list Z) lo hi len a b,
    0 <= lo < hi -> hi < len -> Zlength l = len ->
    replace_Znth lo a (sublist 0 hi l) ++
      replace_Znth 0 b (sublist hi len l) =
    replace_Znth hi b (replace_Znth lo a l)).
  {
    intros l lo hi len a b Hlo Hhi Hlen.
    assert (Hl : l = sublist 0 hi l ++ sublist hi len l).
    {
      symmetry.
      rewrite <- (sublist_split 0 len hi l) by lia.
      apply sublist_self.
      symmetry; exact Hlen.
    }
    rewrite Hl at 3.
    rewrite replace_Znth_app_l by
      (rewrite ?Zlength_sublist0; lia).
    assert (Hprefix_len :
      Zlength (replace_Znth lo a (sublist 0 hi l)) = hi).
    { rewrite Zlength_replace_Znth, Zlength_sublist0; lia. }
    rewrite replace_Znth_app_r by lia.
    rewrite (replace_Znth_nothing hi
      (replace_Znth lo a (sublist 0 hi l)) b) by lia.
    rewrite Hprefix_len.
    replace (hi - hi) with 0 by lia.
    reflexivity.
  }
  replace (j - j) with 0 by lia.
  sep_apply_l_atomic (IntArray.full_to_seg u j
    (replace_Znth i (Znth j l_u 0) (sublist 0 j l_u))).
  sep_apply_l_atomic (IntArray.full_to_seg v j
    (replace_Znth i (Znth j l_v 0) (sublist 0 j l_v))).
  sep_apply_l_atomic (IntArray.full_to_seg w j
    (replace_Znth i (Znth j l_w 0) (sublist 0 j l_w))).
  sep_apply_l_atomic (IntArray.seg_merge_to_full u 0 j n
    (replace_Znth i (Znth j l_u 0) (sublist 0 j l_u))
    (replace_Znth 0 (Znth i l_u 0) (sublist j n l_u))).
  - dump_pre_spatial; lia.
  - sep_apply_l_atomic (IntArray.seg_merge_to_full v 0 j n
      (replace_Znth i (Znth j l_v 0) (sublist 0 j l_v))
      (replace_Znth 0 (Znth i l_v 0) (sublist j n l_v))).
    + dump_pre_spatial; lia.
    + sep_apply_l_atomic (IntArray.seg_merge_to_full w 0 j n
        (replace_Znth i (Znth j l_w 0) (sublist 0 j l_w))
        (replace_Znth 0 (Znth i l_w 0) (sublist j n l_w))).
      * dump_pre_spatial; lia.
      * replace (u + 0 * sizeof(INT)) with u by lia.
        replace (v + 0 * sizeof(INT)) with v by lia.
        replace (w + 0 * sizeof(INT)) with w by lia.
        replace (n - 0) with n by lia.
        rewrite !Hmerge by lia.
        cancel.
Qed.

Lemma proof_of_swap_edge_return_wit_1 : swap_edge_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_swap_edge_return_wit_1_split_goal_spatial.
Qed. 

Lemma proof_of_swap_edge_return_wit_2_split_goal_spatial : swap_edge_return_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (Hmerge : forall (l : list Z) lo hi len a b,
    0 <= lo < hi -> hi < len -> Zlength l = len ->
    replace_Znth lo a (sublist 0 hi l) ++
      replace_Znth 0 b (sublist hi len l) =
    replace_Znth hi b (replace_Znth lo a l)).
  {
    intros l lo hi len a b Hlo Hhi Hlen.
    assert (Hl : l = sublist 0 hi l ++ sublist hi len l).
    {
      symmetry.
      rewrite <- (sublist_split 0 len hi l) by lia.
      apply sublist_self.
      symmetry; exact Hlen.
    }
    rewrite Hl at 3.
    rewrite replace_Znth_app_l by
      (rewrite ?Zlength_sublist0; lia).
    assert (Hprefix_len :
      Zlength (replace_Znth lo a (sublist 0 hi l)) = hi).
    { rewrite Zlength_replace_Znth, Zlength_sublist0; lia. }
    rewrite replace_Znth_app_r by lia.
    rewrite (replace_Znth_nothing hi
      (replace_Znth lo a (sublist 0 hi l)) b) by lia.
    rewrite Hprefix_len.
    replace (hi - hi) with 0 by lia.
    reflexivity.
  }
  assert (Hcomm : forall (l : list Z) idx_i idx_j a b,
    0 <= idx_i -> 0 <= idx_j -> idx_i <> idx_j ->
    replace_Znth idx_j b (replace_Znth idx_i a l) =
    replace_Znth idx_i a (replace_Znth idx_j b l)).
  {
    intros l idx_i idx_j a b Hi Hj Hneq.
    unfold replace_Znth.
    assert (Hcomm_nat : forall ni nj (xs : list Z),
      ni <> nj ->
      replace_nth nj (replace_nth ni xs a) b =
      replace_nth ni (replace_nth nj xs b) a).
    {
      intros ni.
      induction ni as [| ni IH]; intros nj [| x xs] Hnat; simpl.
      - destruct nj; reflexivity.
      - destruct nj; simpl.
        + contradiction Hnat; reflexivity.
        + reflexivity.
      - destruct nj; reflexivity.
      - destruct nj; simpl.
        + reflexivity.
        + f_equal. apply IH. congruence.
    }
    apply Hcomm_nat.
    intro Heq.
    apply Hneq.
    apply Z2Nat.inj in Heq; lia.
  }
  replace (i - i) with 0 by lia.
  sep_apply_l_atomic (IntArray.full_to_seg u i
    (replace_Znth j (Znth i l_u 0) (sublist 0 i l_u))).
  sep_apply_l_atomic (IntArray.full_to_seg v i
    (replace_Znth j (Znth i l_v 0) (sublist 0 i l_v))).
  sep_apply_l_atomic (IntArray.full_to_seg w i
    (replace_Znth j (Znth i l_w 0) (sublist 0 i l_w))).
  sep_apply_l_atomic (IntArray.seg_merge_to_full u 0 i n
    (replace_Znth j (Znth i l_u 0) (sublist 0 i l_u))
    (replace_Znth 0 (Znth j l_u 0) (sublist i n l_u))).
  - dump_pre_spatial; lia.
  - sep_apply_l_atomic (IntArray.seg_merge_to_full v 0 i n
      (replace_Znth j (Znth i l_v 0) (sublist 0 i l_v))
      (replace_Znth 0 (Znth j l_v 0) (sublist i n l_v))).
    + dump_pre_spatial; lia.
    + sep_apply_l_atomic (IntArray.seg_merge_to_full w 0 i n
        (replace_Znth j (Znth i l_w 0) (sublist 0 i l_w))
        (replace_Znth 0 (Znth j l_w 0) (sublist i n l_w))).
      * dump_pre_spatial; lia.
      * replace (u + 0 * sizeof(INT)) with u by lia.
        replace (v + 0 * sizeof(INT)) with v by lia.
        replace (w + 0 * sizeof(INT)) with w by lia.
        replace (n - 0) with n by lia.
        rewrite !Hmerge by lia.
        rewrite (Hcomm l_u j i
          (Znth i l_u 0) (Znth j l_u 0)) by lia.
        rewrite (Hcomm l_v j i
          (Znth i l_v 0) (Znth j l_v 0)) by lia.
        rewrite (Hcomm l_w j i
          (Znth i l_w 0) (Znth j l_w 0)) by lia.
        cancel.
Qed.

Lemma proof_of_swap_edge_return_wit_2 : swap_edge_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_swap_edge_return_wit_2_split_goal_spatial.
Qed. 

Lemma proof_of_swap_edge_return_wit_3_split_goal_1 : swap_edge_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  subst.
  rewrite !replace_Znth_Znth by lia.
  reflexivity.
Qed.

Lemma proof_of_swap_edge_return_wit_3_split_goal_2 : swap_edge_return_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  subst.
  rewrite !replace_Znth_Znth by lia.
  reflexivity.
Qed.

Lemma proof_of_swap_edge_return_wit_3_split_goal_3 : swap_edge_return_wit_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  subst.
  rewrite !replace_Znth_Znth by lia.
  reflexivity.
Qed.

Lemma proof_of_swap_edge_return_wit_3 : swap_edge_return_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_swap_edge_return_wit_3_split_goal_1.
  - Goal_apply proof_of_swap_edge_return_wit_3_split_goal_2.
  - Goal_apply proof_of_swap_edge_return_wit_3_split_goal_3.
Qed. 

Lemma proof_of_swap_edge_partial_solve_wit_1_pure_split_goal_1 : swap_edge_partial_solve_wit_1_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dump_pre_spatial.
  rewrite Znth_sublist by lia.
  f_equal; lia.
Qed.

Lemma proof_of_swap_edge_partial_solve_wit_1_pure_split_goal_2 : swap_edge_partial_solve_wit_1_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dump_pre_spatial.
  rewrite Znth_sublist by lia.
  f_equal; lia.
Qed.

Lemma proof_of_swap_edge_partial_solve_wit_1_pure : swap_edge_partial_solve_wit_1_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_swap_edge_partial_solve_wit_1_pure_split_goal_1.
  - Goal_apply proof_of_swap_edge_partial_solve_wit_1_pure_split_goal_2.
Qed. 

Lemma proof_of_swap_edge_partial_solve_wit_2_pure_split_goal_1 : swap_edge_partial_solve_wit_2_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dump_pre_spatial.
  rewrite Znth_sublist by lia.
  f_equal; lia.
Qed.

Lemma proof_of_swap_edge_partial_solve_wit_2_pure_split_goal_2 : swap_edge_partial_solve_wit_2_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dump_pre_spatial.
  rewrite Znth_sublist by lia.
  f_equal; lia.
Qed.

Lemma proof_of_swap_edge_partial_solve_wit_2_pure : swap_edge_partial_solve_wit_2_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_swap_edge_partial_solve_wit_2_pure_split_goal_1.
  - Goal_apply proof_of_swap_edge_partial_solve_wit_2_pure_split_goal_2.
Qed. 

Lemma proof_of_swap_edge_partial_solve_wit_3_pure_split_goal_1 : swap_edge_partial_solve_wit_3_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dump_pre_spatial.
  rewrite Znth_sublist by lia.
  f_equal; lia.
Qed.

Lemma proof_of_swap_edge_partial_solve_wit_3_pure_split_goal_2 : swap_edge_partial_solve_wit_3_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dump_pre_spatial.
  rewrite Znth_sublist by lia.
  f_equal; lia.
Qed.

Lemma proof_of_swap_edge_partial_solve_wit_3_pure : swap_edge_partial_solve_wit_3_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_swap_edge_partial_solve_wit_3_pure_split_goal_1.
  - Goal_apply proof_of_swap_edge_partial_solve_wit_3_pure_split_goal_2.
Qed. 

Lemma proof_of_swap_edge_partial_solve_wit_4_pure_split_goal_1 : swap_edge_partial_solve_wit_4_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dump_pre_spatial.
  rewrite Znth_sublist by lia.
  f_equal; lia.
Qed.

Lemma proof_of_swap_edge_partial_solve_wit_4_pure_split_goal_2 : swap_edge_partial_solve_wit_4_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dump_pre_spatial.
  rewrite Znth_sublist by lia.
  f_equal; lia.
Qed.

Lemma proof_of_swap_edge_partial_solve_wit_4_pure : swap_edge_partial_solve_wit_4_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_swap_edge_partial_solve_wit_4_pure_split_goal_1.
  - Goal_apply proof_of_swap_edge_partial_solve_wit_4_pure_split_goal_2.
Qed. 

Lemma proof_of_swap_edge_partial_solve_wit_5_pure_split_goal_1 : swap_edge_partial_solve_wit_5_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dump_pre_spatial.
  rewrite Znth_sublist by lia.
  f_equal; lia.
Qed.

Lemma proof_of_swap_edge_partial_solve_wit_5_pure_split_goal_2 : swap_edge_partial_solve_wit_5_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dump_pre_spatial.
  rewrite Znth_sublist by lia.
  f_equal; lia.
Qed.

Lemma proof_of_swap_edge_partial_solve_wit_5_pure : swap_edge_partial_solve_wit_5_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_swap_edge_partial_solve_wit_5_pure_split_goal_1.
  - Goal_apply proof_of_swap_edge_partial_solve_wit_5_pure_split_goal_2.
Qed. 

Lemma proof_of_swap_edge_partial_solve_wit_6_pure_split_goal_1 : swap_edge_partial_solve_wit_6_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dump_pre_spatial.
  rewrite Znth_sublist by lia.
  f_equal; lia.
Qed.

Lemma proof_of_swap_edge_partial_solve_wit_6_pure_split_goal_2 : swap_edge_partial_solve_wit_6_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dump_pre_spatial.
  rewrite Znth_sublist by lia.
  f_equal; lia.
Qed.

Lemma proof_of_swap_edge_partial_solve_wit_6_pure : swap_edge_partial_solve_wit_6_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_swap_edge_partial_solve_wit_6_pure_split_goal_1.
  - Goal_apply proof_of_swap_edge_partial_solve_wit_6_pure_split_goal_2.
Qed. 

Lemma proof_of_partitionByWeight_entail_wit_1 : partitionByWeight_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  Exists l_u l_v l_w edge_order (Znth right l_w 0) left left.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia.
    unfold same_outside_edge_arrays_range.
    intros; repeat split; reflexivity.
Qed. 

Lemma proof_of_partitionByWeight_entail_wit_2_1 : partitionByWeight_entail_wit_2_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  set (u' := replace_Znth j (Znth i l_u1 0)
    (replace_Znth i (Znth j l_u1 0) l_u1)).
  set (v' := replace_Znth j (Znth i l_v1 0)
    (replace_Znth i (Znth j l_v1 0) l_v1)).
  set (w' := replace_Znth j (Znth i l_w1 0)
    (replace_Znth i (Znth j l_w1 0) l_w1)).
  set (o' := replace_Znth j (Znth i edge_order1 (-1))
    (replace_Znth i (Znth j edge_order1 (-1)) edge_order1)).
  assert (Hord' : edge_arrays_ordered_by n orig_u orig_v orig_w u' v' w' o').
  { unfold u', v', w', o'.
    eapply edge_arrays_ordered_swap_positions__partition_loop; eauto; lia. }
  assert (Ho_len : Zlength edge_order1 = n).
  { unfold edge_arrays_ordered_by in PreH15. tauto. }
  assert (Hperm_swap : Permutation edge_order1 o').
  { unfold o'. apply permutation_swap_Znth__partition_loop.
    - rewrite Ho_len. lia.
    - rewrite Ho_len. lia. }
  assert (Hperm' : Permutation edge_order o').
  { eapply Permutation_trans; eauto. }
  assert (Houtside' : same_outside_edge_arrays_range
    l_u l_v l_w edge_order u' v' w' o' left right).
  { unfold u', v', w', o'.
    eapply same_outside_edge_arrays_range_swap_inside__partition_loop;
      eauto; lia. }
  assert (Hbands :
    (forall k, left <= k < i + 1 -> Znth k w' 0 < pivot_w) /\
    (forall k, i + 1 <= k < j + 1 -> pivot_w <= Znth k w' 0) /\
    Znth right w' 0 = pivot_w).
  { unfold w'. eapply partition_scan_swap__partition_loop; eauto; lia. }
  destruct Hbands as [Hlow' [Hhigh' Hpivot']].
  Exists u' v' w' o' pivot_w (i + 1) (j + 1).
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed. 

Lemma proof_of_partitionByWeight_entail_wit_2_2 : partitionByWeight_entail_wit_2_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (Hhigh' : forall k, i <= k < j + 1 ->
    pivot_w <= Znth k l_w1 0).
  { eapply partition_scan_step__partition_loop; eauto; lia. }
  Exists l_u1 l_v1 l_w1 edge_order1
    pivot_w i (j + 1).
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed. 

Lemma proof_of_partitionByWeight_return_wit_1 : partitionByWeight_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (Hjr : j = right) by lia.
  subst j.
  set (u' := replace_Znth right (Znth i l_u1 0)
    (replace_Znth i (Znth right l_u1 0) l_u1)).
  set (v' := replace_Znth right (Znth i l_v1 0)
    (replace_Znth i (Znth right l_v1 0) l_v1)).
  set (w' := replace_Znth right (Znth i l_w1 0)
    (replace_Znth i (Znth right l_w1 0) l_w1)).
  set (o' := replace_Znth right (Znth i edge_order1 (-1))
    (replace_Znth i (Znth right edge_order1 (-1)) edge_order1)).
  assert (Hord' : edge_arrays_ordered_by n orig_u orig_v orig_w u' v' w' o').
  { unfold u', v', w', o'.
    eapply edge_arrays_ordered_swap_positions__partition_loop; eauto; lia. }
  assert (Ho_len : Zlength edge_order1 = n).
  { unfold edge_arrays_ordered_by in PreH14. tauto. }
  assert (Hperm_swap : Permutation edge_order1 o').
  { unfold o'. apply permutation_swap_Znth__partition_loop;
      rewrite Ho_len; lia. }
  assert (Hperm' : Permutation edge_order o').
  { eapply Permutation_trans; eauto. }
  assert (Houtside' : same_outside_edge_arrays_range
    l_u l_v l_w edge_order u' v' w' o' left right).
  { unfold u', v', w', o'.
    eapply same_outside_edge_arrays_range_swap_inside__partition_loop;
      eauto; lia. }
  assert (Hpartitioned :
    edge_arrays_partitioned_by_weight_at w' left right i).
  { unfold w'. eapply partition_finish_swap__partition_loop; eauto; lia. }
  Exists u' v' w' o'.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed. 

Lemma proof_of_partitionByWeight_partial_solve_wit_3_pure_split_goal_1 : partitionByWeight_partial_solve_wit_3_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dump_pre_spatial.
  unfold edge_arrays_ordered_by in PreH22. tauto.
Qed.

Lemma proof_of_partitionByWeight_partial_solve_wit_3_pure_split_goal_2 : partitionByWeight_partial_solve_wit_3_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dump_pre_spatial.
  unfold edge_arrays_ordered_by in PreH22. tauto.
Qed.

Lemma proof_of_partitionByWeight_partial_solve_wit_3_pure_split_goal_3 : partitionByWeight_partial_solve_wit_3_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dump_pre_spatial.
  unfold edge_arrays_ordered_by in PreH22. tauto.
Qed.

Lemma proof_of_partitionByWeight_partial_solve_wit_3_pure : partitionByWeight_partial_solve_wit_3_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_partitionByWeight_partial_solve_wit_3_pure_split_goal_1.
  - Goal_apply proof_of_partitionByWeight_partial_solve_wit_3_pure_split_goal_2.
  - Goal_apply proof_of_partitionByWeight_partial_solve_wit_3_pure_split_goal_3.
Qed. 

Lemma proof_of_partitionByWeight_partial_solve_wit_4_pure_split_goal_1 : partitionByWeight_partial_solve_wit_4_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dump_pre_spatial.
  unfold edge_arrays_ordered_by in PreH19. tauto.
Qed.

Lemma proof_of_partitionByWeight_partial_solve_wit_4_pure_split_goal_2 : partitionByWeight_partial_solve_wit_4_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dump_pre_spatial.
  unfold edge_arrays_ordered_by in PreH19. tauto.
Qed.

Lemma proof_of_partitionByWeight_partial_solve_wit_4_pure_split_goal_3 : partitionByWeight_partial_solve_wit_4_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dump_pre_spatial.
  unfold edge_arrays_ordered_by in PreH19. tauto.
Qed.

Lemma proof_of_partitionByWeight_partial_solve_wit_4_pure : partitionByWeight_partial_solve_wit_4_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_partitionByWeight_partial_solve_wit_4_pure_split_goal_1.
  - Goal_apply proof_of_partitionByWeight_partial_solve_wit_4_pure_split_goal_2.
  - Goal_apply proof_of_partitionByWeight_partial_solve_wit_4_pure_split_goal_3.
Qed. 

Lemma proof_of_quickByWeightRange_return_wit_1 : quickByWeightRange_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (Hperm : Permutation edge_order edge_order1_3).
  { eapply Permutation_trans; [exact PreH18 |].
    eapply Permutation_trans; [exact PreH10 | exact PreH4]. }
  assert (Houtside : same_outside_edge_arrays_range
    l_u l_v l_w edge_order
    l_u1_3 l_v1_3 l_w1_3 edge_order1_3 left right).
  { eapply same_outside_edge_arrays_range_trans__quicksort_results
      with (pivot := retval); eauto; lia. }
  assert (Hsorted : edge_arrays_range_sorted_by_weight
    l_w1_3 left right).
  { eapply edge_arrays_range_sorted_join__quicksort_results
      with (pivot := retval)
        (bu := l_u1) (bv := l_v1) (bo := edge_order1)
        (cu := l_u1_2) (cv := l_v1_2) (co := edge_order1_2)
        (du := l_u1_3) (dv := l_v1_3) (do_ := edge_order1_3)
        (orig_u := orig_u) (orig_v := orig_v) (orig_w := orig_w);
      eauto; lia. }
  Exists l_u1_3 l_v1_3 l_w1_3 edge_order1_3.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed. 

Lemma proof_of_quickByWeightRange_return_wit_2 : quickByWeightRange_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  Exists l_u l_v l_w edge_order.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; try assumption; try apply Permutation_refl;
      try (unfold same_outside_edge_arrays_range; intros; repeat split; reflexivity);
      try (eapply edge_arrays_range_sorted_vacuous__quicksort_results; lia).
Qed. 

Lemma proof_of_quickByWeight_return_wit_1 : quickByWeight_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (Horder_len : Zlength edge_order1 = n).
  { unfold edge_arrays_ordered_by in PreH3. tauto. }
  assert (Hsorted : edge_arrays_sorted_by_weight l_w1 edge_order1).
  { eapply edge_arrays_sorted_full_range__quicksort_results; eauto. }
  Exists l_u1 l_v1 l_w1 edge_order1.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold after_sorted_edge_of_input; tauto.
Qed. 

Lemma proof_of_quickByWeight_return_wit_2 : quickByWeight_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (Hn : n = 0) by lia.
  assert (Horder_len : Zlength edge_order = n).
  { unfold edge_arrays_ordered_by in PreH4. tauto. }
  assert (Hsorted : edge_arrays_sorted_by_weight l_w edge_order).
  { eapply edge_arrays_sorted_full_range__quicksort_results; eauto.
    eapply edge_arrays_range_sorted_vacuous__quicksort_results; lia. }
  Exists l_u l_v l_w edge_order.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; try assumption; try apply Permutation_refl.
    unfold after_sorted_edge_of_input; tauto.
Qed. 

Lemma proof_of_kruskal_entail_wit_1 : kruskal_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (Hn : 2 <= n) by eassumption.
  assert (Hgraph : array_graph n m orig_u
    orig_v orig_w g) by eassumption.
  assert (Henv : KruskalEnv g) by eassumption.
  assert (Hinitial : uf_initial n repr_of) by eassumption.
  assert (Hsafe_initial : safeExec (initStPred g)
    (KruskalProg g) X) by eassumption.
  pose proof (kruskal_initial_scan_state__kruskal_init
    n m orig_u orig_v
    orig_w g edge_order1
    (initSt g) X
    Hn Hgraph Henv eq_refl Hsafe_initial)
    as [Hscan [Hphase [Hconnect [Houtput Hsafe]]]].
  assert (Hconnect_repr : union_find_connectivity_matches_state
    g (initSt g) repr_of).
  { intros x y Hx Hy. specialize (Hconnect x y Hx Hy).
    rewrite (Hinitial x), (Hinitial y).
    - exact Hconnect.
    - eapply array_graph_vertex_in_uf_domain; eauto.
    - eapply array_graph_vertex_in_uf_domain; eauto. }
  Exists l_u1 l_v1 l_w1 edge_order1 (@nil Z) (@nil Z) (@nil Z) (initSt g) repr_of 0 0 retval retval_2 retval_3 retval_4.
  split_pure_spatial.
  - sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_4 (n - 1)).
    sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_3 (n - 1)).
    sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 (n - 1)).
    unfold IntArray.seg; simpl.
    cancel.
    split_pure_spatial; [cancel | split_pures; dump_pre_spatial; reflexivity].
  - split_pures; dump_pre_spatial; auto; try lia.
Qed. 

Lemma proof_of_kruskal_entail_wit_2 : kruskal_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (Hgraph : array_graph n m orig_u
    orig_v orig_w g) by eassumption.
  assert (Henv : KruskalEnv g) by eassumption.
  assert (Hsorted : after_sorted_edge_of_input m orig_u
    orig_v orig_w l_u l_v l_w edge_order)
    by eassumption.
  assert (Hi : 0 <= i < m) by lia.
  pose proof (sorted_edge_endpoints_range__kruskal_scan_control
    n m orig_u orig_v
    orig_w l_u l_v l_w edge_order g i
    Hgraph Henv Hsorted Hi) as [[Hu Hu'] [Hv Hv']].
  Exists l_u l_v l_w edge_order l_out_u l_out_v l_out_w s repr_of.
  split_pure_spatial.
  - cancel (UF uf n repr_of).
    cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
Qed. 

Lemma proof_of_kruskal_entail_wit_3 : kruskal_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  subst edge_u edge_v edge_w.
  assert (Hrepr_neq :
      repr_of (Znth i l_u 0) <> repr_of (Znth i l_v 0)).
  { congruence. }
  pose proof (kruskal_graph_valid g PreH26) as Hg.
  pose proof (selected_sorted_edge__kruskal_selected_transition
    n m orig_u orig_v
    orig_w g l_u l_v l_w
    edge_order i chosen s repr_of PreH25 PreH27 Hg PreH28 PreH30
    Hrepr_neq ltac:(lia)) as [Hselected [Hpair Hweight]].
  pose proof (kruskal_union_add_edge_transition__kruskal_selected_transition
    g edge_order i chosen s
    (Znth i l_u 0) (Znth i l_v 0) (Znth i edge_order (-1))
    PreH26 PreH28 Hselected Hpair
    ltac:(rewrite (array_graph_edge_count _ _ _ _ _ _ PreH25); lia)
    ltac:(rewrite (array_graph_vertex_count _ _ _ _ _ _ PreH25); lia))
    as [Hadd [Hscan_next Hphase_next]].
  pose proof PreH28 as Hscan_old.
  destruct Hscan_old as [_ [_ [_ [_ [Hgreedy_old _]]]]].
  destruct Hgreedy_old as [_ [_ [Hvalid_old Hvertex_old]]].
  pose proof (selected_edge_not_in_forest__kruskal_selected_transition
    g edge_order i chosen s (Znth i edge_order (-1))
    Hvalid_old PreH28 Hselected) as Hnew.
  pose proof (add_edge_uf_merge_connectivity__kruskal_selected_transition
    n m orig_u orig_v
    orig_w g s repr_of repr_of1
    (Znth i l_u 0) (Znth i l_v 0) (Znth i edge_order (-1))
    PreH25 Hvalid_old Hvertex_old PreH30 PreH1 Hpair Hnew)
    as Hconn_next.
  pose proof (output_prefix_matches_state_append__kruskal_selected_transition
    g chosen l_out_u l_out_v l_out_w s
    (Znth i l_u 0) (Znth i l_v 0) (Znth i l_w 0)
    (Znth i edge_order (-1)) PreH31 Hvalid_old Hnew Hpair Hweight)
    as Hout_next.
  pose proof (safeExec_kruskal_selected_step__kruskal_selected_transition
    g edge_order i s
    {| Kruskal.graph_in_state := add_edge_graph s.(Kruskal.graph_in_state)
       (Znth i l_u 0) (Znth i l_v 0) (Znth i edge_order (-1)) |}
    (Znth i edge_order (-1)) (Znth i l_u 0) (Znth i l_v 0)
    X Hselected Hpair Hadd PreH32) as Hsafe_next.
  assert (Hufdiff :
    uf_different_class repr_of (Znth i l_u 0) (Znth i l_v 0)).
  { unfold uf_different_class. exact Hrepr_neq. }
  Exists l_u l_v l_w edge_order l_out_u l_out_v l_out_w (l_out_u ++ Znth i l_u 0 :: nil) (l_out_v ++ Znth i l_v 0 :: nil) (l_out_w ++ Znth i l_w 0 :: nil) s {| Kruskal.graph_in_state := add_edge_graph s.(Kruskal.graph_in_state)
       (Znth i l_u 0) (Znth i l_v 0) (Znth i edge_order (-1)) |} repr_of repr_of1 (Znth i edge_order (-1)).
  split_pure_spatial.
  - cancel (IntArray.full u m l_u).
    cancel (IntArray.full v m l_v).
    cancel (IntArray.full w m l_w).
    cancel (UF uf n repr_of1).
    cancel (IntArray.seg out_u 0 (chosen + 1)
      (l_out_u ++ Znth i l_u 0 :: nil)).
    cancel (IntArray.undef_seg out_u (chosen + 1) (n - 1)).
    cancel (IntArray.seg out_v 0 (chosen + 1)
      (l_out_v ++ Znth i l_v 0 :: nil)).
    cancel (IntArray.undef_seg out_v (chosen + 1) (n - 1)).
    cancel (IntArray.seg out_w 0 (chosen + 1)
      (l_out_w ++ Znth i l_w 0 :: nil)).
    cancel (IntArray.undef_seg out_w (chosen + 1) (n - 1)).
  - split_pures; dump_pre_spatial;
      try solve [auto | lia | exact Hselected | exact Hpair |
        exact Hadd | exact PreH1 | exact Hscan_next | exact Hphase_next |
        exact Hconn_next | exact Hout_next | exact Hsafe_next |
        exact Hufdiff].
    all: replace (chosen + 1 - 1) with chosen by lia; assumption.
Qed. 

Lemma proof_of_kruskal_entail_wit_4 : kruskal_entail_wit_4.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (Hrepr_eq :
      repr_of (Znth i l_u 0) = repr_of (Znth i l_v 0)).
  { rewrite <- PreH7, <- PreH8. congruence. }
  assert (Hsame : uf_same_class repr_of edge_u edge_v).
  { unfold uf_same_class, same_class. congruence. }
  pose proof
    (scanned_prefix_extend_nonselectable__kruskal_scan_control
      n m orig_u orig_v
      orig_w l_u l_v l_w edge_order
      g i chosen s repr_of
      PreH24 PreH25 PreH26 PreH27 PreH29 ltac:(lia) Hrepr_eq)
    as Hscan_next.
  Exists l_u l_v l_w edge_order l_out_u l_out_v l_out_w s repr_of.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial;
      try solve [auto | lia | exact Hsame | exact Hscan_next].
Qed. 

Lemma proof_of_kruskal_entail_wit_5_1 : kruskal_entail_wit_5_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  Exists l_u l_v l_w edge_order l_out_u1 l_out_v1 l_out_w1 s_next repr_of1.
  split_pure_spatial.
  - repeat cancel.
  - split_pures;
      try (dump_pre_spatial; assumption);
      try (dump_pre_spatial; reflexivity);
      try (dump_pre_spatial; lia).
Qed. 

Lemma proof_of_kruskal_entail_wit_5_2 : kruskal_entail_wit_5_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  Exists l_u l_v l_w edge_order l_out_u l_out_v l_out_w s repr_of.
  split_pure_spatial.
  - repeat cancel.
  - split_pures;
      try (dump_pre_spatial; assumption);
      try (dump_pre_spatial; reflexivity);
      try (dump_pre_spatial; lia).
Qed. 

Lemma proof_of_kruskal_entail_wit_6 : kruskal_entail_wit_6.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  Exists l_u l_v l_w edge_order l_out_u l_out_v l_out_w s_after repr_of_after (i + 1) chosen uf out_u out_v out_w.
  split_pure_spatial.
  - repeat cancel.
  - split_pures;
      try (dump_pre_spatial; assumption);
      try (dump_pre_spatial; reflexivity);
      try (dump_pre_spatial; lia).
Qed. 

Lemma proof_of_kruskal_return_wit_1 : kruskal_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (Hchosen : chosen = n - 1).
  { eapply kruskal_exhausted_scan_complete__kruskal_exit_result; eauto. }
  subst chosen.
  assert (Hresult : kruskal_result_graph_matches_array
    l_out_u l_out_v l_out_w g s.(Kruskal.graph_in_state)).
  { eapply kruskal_completed_output_graph__kruskal_exit_result; eauto. }
  assert (Hvertex_count : graph_vertex_count g = n).
  { eapply array_graph_vertex_count; eassumption. }
  assert (Hcomplete : ~ exists e, state_selectable_edge g s e).
  { eapply kruskal_scan_phase_complete; [eassumption |].
    rewrite Hvertex_count. reflexivity. }
  assert (Hsafe : safeExec
    (kruskal_state_graph_matches s.(Kruskal.graph_in_state))
    (return tt) X).
  { eapply safeExec_Kruskal_complete_return__kruskal_exit_result; eauto. }
  Exists l_u l_v l_w edge_order l_out_u l_out_v l_out_w s.(Kruskal.graph_in_state) out_u out_v out_w.
  split_pure_spatial.
  - repeat rewrite IntArray.undef_seg_empty.
    sep_apply_l_atomic (IntArray.seg_to_full out_u 0 (n - 1) l_out_u).
    sep_apply_l_atomic (IntArray.seg_to_full out_v 0 (n - 1) l_out_v).
    sep_apply_l_atomic (IntArray.seg_to_full out_w 0 (n - 1) l_out_w).
    replace (out_u + 0 * sizeof ( INT )) with out_u by lia.
    replace (out_v + 0 * sizeof ( INT )) with out_v by lia.
    replace (out_w + 0 * sizeof ( INT )) with out_w by lia.
    repeat rewrite Z.sub_0_r.
    repeat cancel.
  - split_pures; dump_pre_spatial; auto.
Qed. 

Lemma proof_of_kruskal_return_wit_2 : kruskal_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (Hchosen : chosen = n - 1) by lia.
  subst chosen.
  assert (Hresult : kruskal_result_graph_matches_array
    l_out_u l_out_v l_out_w g s.(Kruskal.graph_in_state)).
  { eapply kruskal_completed_output_graph__kruskal_exit_result; eauto. }
  assert (Hvertex_count : graph_vertex_count g = n).
  { eapply array_graph_vertex_count; eassumption. }
  assert (Hcomplete : ~ exists e, state_selectable_edge g s e).
  { eapply kruskal_scan_phase_complete; [eassumption |].
    rewrite Hvertex_count. reflexivity. }
  assert (Hsafe : safeExec
    (kruskal_state_graph_matches s.(Kruskal.graph_in_state))
    (return tt) X).
  { eapply safeExec_Kruskal_complete_return__kruskal_exit_result; eauto. }
  Exists l_u l_v l_w edge_order l_out_u l_out_v l_out_w s.(Kruskal.graph_in_state) out_u out_v out_w.
  split_pure_spatial.
  - sep_apply_l_atomic (IntArray.seg_to_full out_u 0 (n - 1) l_out_u).
    sep_apply_l_atomic (IntArray.seg_to_full out_v 0 (n - 1) l_out_v).
    sep_apply_l_atomic (IntArray.seg_to_full out_w 0 (n - 1) l_out_w).
    replace (out_u + 0 * sizeof ( INT )) with out_u by lia.
    replace (out_v + 0 * sizeof ( INT )) with out_v by lia.
    replace (out_w + 0 * sizeof ( INT )) with out_w by lia.
    repeat rewrite Z.sub_0_r.
    repeat cancel.
  - split_pures; dump_pre_spatial; auto.
Qed. 

Lemma proof_of_kruskal_partial_solve_wit_9_pure_split_goal_1 : kruskal_partial_solve_wit_9_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  pose proof (sorted_edge_endpoints_range__kruskal_scan_control
    n m orig_u orig_v
    orig_w l_u l_v l_w edge_order g i
    PreH25 PreH26 PreH27 ltac:(lia)) as [[Hu Hu'] [Hv Hv']].
  dump_pre_spatial; lia.
Qed.

Lemma proof_of_kruskal_partial_solve_wit_9_pure_split_goal_2 : kruskal_partial_solve_wit_9_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  pose proof (sorted_edge_endpoints_range__kruskal_scan_control
    n m orig_u orig_v
    orig_w l_u l_v l_w edge_order g i
    PreH25 PreH26 PreH27 ltac:(lia)) as [[Hu Hu'] [Hv Hv']].
  dump_pre_spatial; lia.
Qed.

Lemma proof_of_kruskal_partial_solve_wit_9_pure : kruskal_partial_solve_wit_9_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_kruskal_partial_solve_wit_9_pure_split_goal_1.
  - Goal_apply proof_of_kruskal_partial_solve_wit_9_pure_split_goal_2.
Qed. 

Lemma proof_of_kruskal_partial_solve_wit_10_pure_split_goal_1 : kruskal_partial_solve_wit_10_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  pose proof (sorted_edge_endpoints_range__kruskal_scan_control
    n m orig_u orig_v
    orig_w l_u l_v l_w edge_order g i
    PreH30 PreH31 PreH32 ltac:(lia)) as [[Hu Hu'] [Hv Hv']].
  dump_pre_spatial; lia.
Qed.

Lemma proof_of_kruskal_partial_solve_wit_10_pure_split_goal_2 : kruskal_partial_solve_wit_10_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  pose proof (sorted_edge_endpoints_range__kruskal_scan_control
    n m orig_u orig_v
    orig_w l_u l_v l_w edge_order g i
    PreH30 PreH31 PreH32 ltac:(lia)) as [[Hu Hu'] [Hv Hv']].
  dump_pre_spatial; lia.
Qed.

Lemma proof_of_kruskal_partial_solve_wit_10_pure : kruskal_partial_solve_wit_10_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_kruskal_partial_solve_wit_10_pure_split_goal_1.
  - Goal_apply proof_of_kruskal_partial_solve_wit_10_pure_split_goal_2.
Qed. 

Lemma proof_of_kruskal_low_level_spec_entail_high_level_spec : kruskal_low_level_spec_entail_high_level_spec.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  pose proof
    (safeExec_kruskal_return_is_mst__high_level_refinement
       g g H4) as [Hsafe _].
  Exists orig_u orig_v
    orig_w g
    (fun _ s => return_is_mst g
       s.(Kruskal.graph_in_state)).
  split_pure_spatial.
  - cancel (IntArray.full u m orig_u).
    cancel (IntArray.full v m orig_v).
    cancel (IntArray.full w m orig_w).
    Intros_r retval.
    apply derivable1_wand_sepcon_adjoint.
    Intros l_u_2 l_v_2 l_w_2 edge_order_2 lru_2 lrv_2 lrw_2
      rg_2 retval_ru_2 retval_rv_2 retval_rw_2.
    Exists l_u_2 l_v_2 l_w_2 edge_order_2 lru_2 lrv_2 lrw_2
      rg_2 retval_ru_2 retval_rv_2 retval_rw_2.
    repeat (split_pure_spatial || split_pures).
    + cancel (IntArray.full u m l_u_2).
      cancel (IntArray.full v m l_v_2).
      cancel (IntArray.full w m l_w_2).
      cancel ((&((retval) # struct "mst_tree" ->ₛ "ru")) # Ptr |-> retval_ru_2).
      cancel (IntArray.full retval_ru_2 (n - 1) lru_2).
      cancel ((&((retval) # struct "mst_tree" ->ₛ "rv")) # Ptr |-> retval_rv_2).
      cancel (IntArray.full retval_rv_2 (n - 1) lrv_2).
      cancel ((&((retval) # struct "mst_tree" ->ₛ "rw")) # Ptr |-> retval_rw_2).
      cancel (IntArray.full retval_rw_2 (n - 1) lrw_2).
    + dump_pre_spatial.
      pose proof
        (safeExec_kruskal_return_is_mst__high_level_refinement
           g rg_2 H4) as [_ Hreturn_rg].
      apply Hreturn_rg; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
  - repeat (split_pure_spatial || split_pures); dump_pre_spatial; assumption.
Qed. 
