From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.convex_hull Require Import graham_scan_goal.
From SimpleC.EE.Applications_human.convex_hull Require Import graham_scan_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.convex_hull.convex_hull_lib.
Require Import SimpleC.EE.QCP_demos_LLM.sll_merge_rel_lib.
Local Open Scope monad.
From AUXLib Require Import Idents relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
Local Open Scope sac.
#[local] Existing Instance PointCEnv.

Require Import SimpleC.EE.Applications_human.convex_hull.graham_scan_proof_manual3.

Lemma proof_of_graham_scan_entail_wit_1_split_goal_1 : graham_scan_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold point_leftmost_prefix.
  apply point_leftmost_prefix_init.
  lia.
Qed.

Lemma proof_of_graham_scan_entail_wit_1 : graham_scan_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_graham_scan_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_graham_scan_entail_wit_2_1_split_goal_1 : graham_scan_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold point_leftmost_prefix in *.
  eapply point_leftmost_prefix_step_update; eauto; try lia.
  apply point_cmp_leftdown_lt_point_leftdown.
  rewrite <- (point_mk_eta (Znth i pts_l default_point)).
  rewrite <- (point_mk_eta (Znth pivot_idx pts_l default_point)).
  rewrite (Znth_indep pts_l i default_point inhabitant) by lia.
  rewrite (Znth_indep pts_l pivot_idx default_point inhabitant) by lia.
  match goal with
  | Hlt : ?retval < 0,
    Heq : ?retval = point_cmp_leftdown _ _ |- point_cmp_leftdown _ _ < 0 =>
      rewrite <- Heq; exact Hlt
  end.
Qed.

Lemma proof_of_graham_scan_entail_wit_2_1 : graham_scan_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_graham_scan_entail_wit_2_1_split_goal_1.
Qed.

Lemma proof_of_graham_scan_entail_wit_2_2_split_goal_1 : graham_scan_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold point_leftmost_prefix in *.
  eapply point_leftmost_prefix_step_keep; eauto; try lia.
  apply point_cmp_leftdown_nonneg_point_leftdown_flip.
  rewrite <- (point_mk_eta (Znth i pts_l default_point)).
  rewrite <- (point_mk_eta (Znth pivot_idx pts_l default_point)).
  rewrite (Znth_indep pts_l i default_point inhabitant) by lia.
  rewrite (Znth_indep pts_l pivot_idx default_point inhabitant) by lia.
  match goal with
  | Hge : 0 <= ?retval,
    Heq : ?retval = point_cmp_leftdown _ _ |- _ =>
      rewrite <- Heq; lia
  | Hge : ?retval >= 0,
    Heq : ?retval = point_cmp_leftdown _ _ |- _ =>
      rewrite <- Heq; lia
  | Hge : 0 <= ?retval,
    Heq : point_cmp_leftdown _ _ = ?retval |- _ =>
      rewrite Heq; lia
  | Hge : ?retval >= 0,
    Heq : point_cmp_leftdown _ _ = ?retval |- _ =>
      rewrite Heq; lia
  end.
Qed.

Lemma proof_of_graham_scan_entail_wit_2_2 : graham_scan_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_graham_scan_entail_wit_2_2_split_goal_1.
Qed.

Lemma proof_of_graham_scan_entail_wit_3_1 : graham_scan_entail_wit_3_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  set (pts_pivot := point_swap pts_l 0 pivot_idx).
  set (pivot0 :=
         point_mk (point_x (Znth 0 pts_pivot inhabitant))
                  (point_y (Znth 0 pts_pivot inhabitant))).
  set (tail_sorted := sublist 1 n pts_out).
  Exists pts_pivot pts_out tail_sorted pivot0.
  assert (Hpivot_out :
            Znth 0 pts_out default_point =
            Znth 0 pts_pivot default_point).
  {
    subst pts_pivot.
    unfold point_same_outside_range in PreH5.
    destruct PreH5 as [_ Hsame].
    apply Hsame.
    - rewrite Zlength_point_swap. lia.
    - left. lia.
  }
  assert (Hpivot0_out : pivot0 = Znth 0 pts_out default_point).
  {
    subst pivot0 pts_pivot.
    rewrite (Znth_indep (point_swap pts_l 0 pivot_idx) 0 inhabitant default_point)
      by (rewrite Zlength_point_swap; lia).
    rewrite <- Hpivot_out.
    destruct (Znth 0 pts_out default_point).
    reflexivity.
  }
  assert (Hpts_out_cons : pts_out = pivot0 :: tail_sorted).
  {
    subst tail_sorted.
    eapply point_list_cons_sublist_1_by_fields
      with (d := default_point); eauto; try lia.
    - subst pivot0. rewrite <- Hpivot0_out. reflexivity.
    - subst pivot0. rewrite <- Hpivot0_out. reflexivity.
  }
  assert (Hperm_point : point_permutation pts_pivot pts_out).
  {
    subst pts_pivot.
    exact PreH4.
  }
  split_pure_spatial.
  - rewrite Hpts_out_cons.
    sep_apply_l_atomic
      (PointArray.full_split_to_missing_i pts 0 n
         (pivot0 :: tail_sorted) default_point).
    + dump_pre_spatial. lia.
    + simpl.
      sep_apply_l_atomic (PointArray.missing_i_to_seg_head pts 0 n pivot0 tail_sorted).
      sep_apply_l_atomic (PointArray.seg_to_full pts 1 n tail_sorted).
      replace ((n - 1) + 1) with n by lia.
      cancel (PointArray.undef_full hull n).
      rewrite Z.add_0_r, Z.mul_1_l.
      change (PointArray.full (pts + sizeof("Point")) (n - 1) tail_sorted **
        store_point pts pivot0 |-- store_point pts pivot0 **
        PointArray.full (pts + sizeof("Point")) (n - 1) tail_sorted).
      cancel (store_point pts pivot0).
      cancel (PointArray.full (pts + sizeof("Point")) (n - 1) tail_sorted).
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
    + subst tail_sorted. rewrite Zlength_sublist; lia.
    + subst tail_sorted.
      eapply points_in_bound_sublist; eauto; lia.
    + rewrite Hpivot0_out.
      eapply points_in_bound_Znth; eauto; lia.
    + unfold point_leftmost_prefix in PreH17.
      replace i with n in PreH17 by lia.
      exact PreH17.
    + subst tail_sorted.
      eapply point_sorted_range_tail_point_polar_sorted.
      * reflexivity.
      * lia.
      * lia.
      * subst pivot0.
        exact PreH6.
    + eapply point_leftmost_prefix_sorted_tail_leftmost
        with (l := pts_l) (pivot_idx := pivot_idx) (n := n)
             (pts_pivot := pts_pivot) (pts_sorted := pts_out).
      * lia.
      * unfold point_leftmost_prefix in PreH17.
        replace i with n in PreH17 by lia.
        exact PreH17.
      * subst pts_pivot. reflexivity.
      * rewrite Hpivot0_out. rewrite Hpivot_out. reflexivity.
      * lia.
      * subst tail_sorted. reflexivity.
      * exact Hperm_point.
    + rewrite (Znth_indep pts_out 0 inhabitant default_point) by lia.
      rewrite (Znth_indep pts_pivot 0 inhabitant default_point)
        by (subst pts_pivot; rewrite Zlength_point_swap; lia).
      rewrite Hpivot_out.
      reflexivity.
    + rewrite (Znth_indep pts_out 0 inhabitant default_point) by lia.
      rewrite (Znth_indep pts_pivot 0 inhabitant default_point)
        by (subst pts_pivot; rewrite Zlength_point_swap; lia).
      rewrite Hpivot_out.
      reflexivity.
Qed.

Lemma proof_of_graham_scan_entail_wit_3_2 : graham_scan_entail_wit_3_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  set (pts_pivot := point_swap pts_l 0 pivot_idx).
  set (pivot0 :=
         point_mk (point_x (Znth 0 pts_l inhabitant))
                  (point_y (Znth 0 pts_l inhabitant))).
  set (tail_sorted := sublist 1 n pts_out).
  Exists pts_pivot pts_out tail_sorted pivot0.
  assert (Hpivot_out :
            Znth 0 pts_out default_point = Znth 0 pts_l default_point).
  {
    subst pts_pivot.
    unfold point_same_outside_range in PreH5.
    destruct PreH5 as [_ Hsame].
    apply Hsame.
    - rewrite PreH17. lia.
    - left. lia.
  }
  assert (Hpivot0_out : pivot0 = Znth 0 pts_out default_point).
  {
    subst pivot0.
    rewrite (Znth_indep pts_l 0 inhabitant default_point) by lia.
    rewrite <- Hpivot_out.
    destruct (Znth 0 pts_out default_point).
    reflexivity.
  }
  assert (Hpts_out_cons : pts_out = pivot0 :: tail_sorted).
  {
    subst tail_sorted.
    eapply point_list_cons_sublist_1_by_fields
      with (d := default_point); eauto; try lia.
    - subst pivot0. rewrite <- Hpivot0_out. reflexivity.
    - subst pivot0. rewrite <- Hpivot0_out. reflexivity.
  }
  assert (Hperm_point : point_permutation pts_pivot pts_out).
  {
    subst pts_pivot.
    rewrite PreH7.
    rewrite point_swap_0_0.
    exact PreH4.
  }
  split_pure_spatial.
  - rewrite Hpts_out_cons.
    sep_apply_l_atomic
      (PointArray.full_split_to_missing_i pts 0 n
         (pivot0 :: tail_sorted) default_point).
    + dump_pre_spatial. lia.
    + simpl.
      sep_apply_l_atomic (PointArray.missing_i_to_seg_head pts 0 n pivot0 tail_sorted).
      sep_apply_l_atomic (PointArray.seg_to_full pts 1 n tail_sorted).
      replace ((n - 1) + 1) with n by lia.
      cancel (PointArray.undef_full hull n).
      rewrite Z.add_0_r, Z.mul_1_l.
      change (PointArray.full (pts + sizeof("Point")) (n - 1) tail_sorted **
        store_point pts pivot0 |-- store_point pts pivot0 **
        PointArray.full (pts + sizeof("Point")) (n - 1) tail_sorted).
      cancel (store_point pts pivot0).
      cancel (PointArray.full (pts + sizeof("Point")) (n - 1) tail_sorted).
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
    + subst tail_sorted. rewrite Zlength_sublist; lia.
    + subst tail_sorted.
      eapply points_in_bound_sublist; eauto; lia.
    + rewrite Hpivot0_out.
      eapply points_in_bound_Znth; eauto; lia.
    + unfold point_leftmost_prefix in PreH16.
      replace i with n in PreH16 by lia.
      exact PreH16.
    + subst tail_sorted.
      eapply point_sorted_range_tail_point_polar_sorted.
      * reflexivity.
      * lia.
      * lia.
      * subst pivot0.
        exact PreH6.
    + eapply point_leftmost_prefix_sorted_tail_leftmost
        with (l := pts_l) (pivot_idx := pivot_idx) (n := n)
             (pts_pivot := pts_pivot) (pts_sorted := pts_out).
      * lia.
      * unfold point_leftmost_prefix in PreH16.
        replace i with n in PreH16 by lia.
        exact PreH16.
      * subst pts_pivot. reflexivity.
      * rewrite Hpivot0_out.
        subst pts_pivot.
        rewrite PreH7.
        rewrite point_swap_0_0.
        exact Hpivot_out.
      * lia.
      * subst tail_sorted. reflexivity.
      * exact Hperm_point.
    + rewrite (Znth_indep pts_out 0 inhabitant default_point) by lia.
      rewrite (Znth_indep pts_l 0 inhabitant default_point) by lia.
      rewrite Hpivot_out.
      reflexivity.
    + rewrite (Znth_indep pts_out 0 inhabitant default_point) by lia.
      rewrite (Znth_indep pts_l 0 inhabitant default_point) by lia.
      rewrite Hpivot_out.
      reflexivity.
Qed.

Lemma proof_of_graham_scan_return_wit_1 : graham_scan_return_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  replace ((n - 1) + 1) with n by lia.
  prop_apply (PointArray.undef_seg_valid hull retval n).
  Intros.
  Exists pts_sorted hull_out.
  assert (Hpts_sorted_cons : pts_sorted = pivot0 :: tail_sorted).
  {
    eapply point_list_cons_sublist_1_by_fields
      with (n := n) (d := inhabitant); eauto; try lia.
    - rewrite PreH8; exact PreH22.
    - rewrite PreH8; exact PreH23.
  }
  assert (Hperm_l_pivot : point_permutation pts_l pts_pivot).
  {
    subst pts_pivot.
    apply point_swap_permutation;
      unfold point_leftmost_prefix in *; lia.
  }
  assert (Hperm_l_sorted : point_permutation pts_l pts_sorted).
  {
    unfold point_permutation in *.
    eapply Permutation_trans; eauto.
  }
  assert (Hhull_l : is_convex_hull pts_l hull_out).
  {
    eapply is_convex_hull_base_permutation.
    - exact Hperm_l_sorted.
    - rewrite Hpts_sorted_cons; exact PreH4.
  }
  assert (Hhull_nonempty : 1 <= Zlength hull_out).
  {
    eapply is_convex_hull_base_nonempty_hull_nonempty
      with (base := pivot0 :: tail_sorted) (p := pivot0).
    - simpl. auto.
    - exact PreH4.
  }
  split_pure_spatial.
  - rewrite Hpts_sorted_cons.
    assert (Htail : tail = pts + sizeof("Point")) by
      (rewrite PreH5; change (sizeof(struct "Point")) with (sizeof("Point")); ring).
    rewrite Htail.
    sep_apply_l_atomic (point_array_cons_full pts n pivot0 tail_sorted).
    + dump_pre_spatial. lia.
    + cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try lia.
Qed.

Lemma proof_of_graham_scan_partial_solve_wit_11_pure_split_goal_1 : graham_scan_partial_solve_wit_11_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  rewrite Zlength_point_swap; lia.
Qed.

Lemma proof_of_graham_scan_partial_solve_wit_11_pure_split_goal_2 : graham_scan_partial_solve_wit_11_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  apply points_in_bound_point_swap; eauto; lia.
Qed.

Lemma proof_of_graham_scan_partial_solve_wit_11_pure_split_goal_3 : graham_scan_partial_solve_wit_11_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  eapply points_in_bound_Znth_point_mk.
  - apply points_in_bound_point_swap; eauto; lia.
  - rewrite Zlength_point_swap; lia.
Qed.

Lemma proof_of_graham_scan_partial_solve_wit_11_pure_split_goal_4 : graham_scan_partial_solve_wit_11_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  replace (point_mk (point_x (Znth 0 (point_swap pts_l 0 pivot_idx) inhabitant))
                    (point_y (Znth 0 (point_swap pts_l 0 pivot_idx) inhabitant)))
    with (Znth 0 (point_swap pts_l 0 pivot_idx) default_point).
  - eapply point_leftmost_prefix_leftmost_point_swap with (n := n); eauto.
    match goal with
    | Hprefix : point_leftmost_prefix pts_l pivot_idx i |- _ =>
        unfold point_leftmost_prefix in Hprefix;
        replace i with n in Hprefix by lia;
        exact Hprefix
    end.
  - rewrite (Znth_indep (point_swap pts_l 0 pivot_idx) 0
               inhabitant default_point)
      by (rewrite Zlength_point_swap; lia).
    destruct (Znth 0 (point_swap pts_l 0 pivot_idx) default_point).
    reflexivity.
Qed.

Lemma proof_of_graham_scan_partial_solve_wit_11_pure : graham_scan_partial_solve_wit_11_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_graham_scan_partial_solve_wit_11_pure_split_goal_1.
  - Goal_apply proof_of_graham_scan_partial_solve_wit_11_pure_split_goal_2.
  - Goal_apply proof_of_graham_scan_partial_solve_wit_11_pure_split_goal_3.
  - Goal_apply proof_of_graham_scan_partial_solve_wit_11_pure_split_goal_4.
Qed.

Lemma proof_of_graham_scan_partial_solve_wit_12_pure_split_goal_1 : graham_scan_partial_solve_wit_12_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  eapply points_in_bound_Znth_point_mk; eauto; lia.
Qed.

Lemma proof_of_graham_scan_partial_solve_wit_12_pure_split_goal_2 : graham_scan_partial_solve_wit_12_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  replace (point_mk (point_x (Znth 0 pts_l inhabitant))
                    (point_y (Znth 0 pts_l inhabitant)))
    with (Znth pivot_idx pts_l default_point).
  - apply point_leftmost_prefix_leftmost.
    match goal with H : point_leftmost_prefix pts_l pivot_idx i |- _ =>
      unfold point_leftmost_prefix in H;
      replace i with (Zlength pts_l) in H by lia; exact H
    end.
  - replace pivot_idx with 0 by lia.
    rewrite (Znth_indep pts_l 0 inhabitant default_point) by lia.
    destruct (Znth 0 pts_l default_point); reflexivity.
Qed.

Lemma proof_of_graham_scan_partial_solve_wit_12_pure : graham_scan_partial_solve_wit_12_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_graham_scan_partial_solve_wit_12_pure_split_goal_1.
  - Goal_apply proof_of_graham_scan_partial_solve_wit_12_pure_split_goal_2.
Qed.

Lemma proof_of_build_hull_from_sorted_tail_low_level_spec_entail_high_level_spec : build_hull_from_sorted_tail_low_level_spec_entail_high_level_spec.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists pivot0 l
    (fun _ stk => is_convex_hull
       (pivot0 :: l) (rev stk)).
  split_pure_spatial.
  - cancel (store_point pivot pivot0).
    cancel (PointArray.full sorted_tail tail_n l).
    cancel (PointArray.undef_full hull (tail_n + 1)).
    Intros_r retval.
    apply derivable1_wand_sepcon_adjoint.
    Intros stk. Intros.
    Exists (rev stk).
    repeat progress (split_pure_spatial || split_pures).
    + cancel (store_point pivot pivot0).
      cancel (PointArray.full sorted_tail tail_n l).
      cancel (PointArray.seg hull 0 retval (rev stk)).
      cancel (PointArray.undef_seg hull retval (tail_n + 1)).
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      match goal with Hret : safeExec _ (ret _) _ |- _ =>
        apply safeExec_ret in Hret as (stk_final & Hstk & Hpost)
      end.
      sets_unfold in Hpost.
      hnf in Hstk. subst stk_final.
      exact Hpost.
  - repeat progress (split_pure_spatial || split_pures).
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      eapply safeExec_X_subset.
      * apply Hoare_result_state.
        apply point_polar_sorted_build_hull_convex_hull_rev_stack;
          try assumption.
        destruct l.
        -- rewrite Zlength_nil in *. lia.
        -- discriminate.
      * apply safeExec_result_state.
        exists empty_point_stack.
        unfold empty_point_stack.
        reflexivity.
Qed.
