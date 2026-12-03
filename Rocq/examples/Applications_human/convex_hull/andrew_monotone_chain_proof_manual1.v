From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.convex_hull Require Import andrew_monotone_chain_goal.
From SimpleC.EE.Applications_human.convex_hull Require Import andrew_monotone_chain_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.convex_hull.convex_hull_lib.
Require Import SimpleC.EE.QCP_demos_LLM.sll_merge_rel_lib.
Local Open Scope monad.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
Local Open Scope sac.

Lemma proof_of_cmp_xy_return_wit_1_split_goal_1 : cmp_xy_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold point_cmp_leftdown.
  simpl.
  destruct (Z_lt_dec a_x b_x) as [Hxlt | Hxlt]; [lia |].
  destruct (Z_gt_dec a_x b_x) as [Hxgt | Hxgt]; [lia |].
  destruct (Z_lt_dec a_y b_y) as [Hylt | Hylt]; [lia |].
  destruct (Z_gt_dec a_y b_y) as [Hygt | Hygt]; [lia |].
  lia.
Qed.

Lemma proof_of_cmp_xy_return_wit_1 : cmp_xy_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cmp_xy_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_cmp_xy_return_wit_2_split_goal_1 : cmp_xy_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold point_cmp_leftdown.
  simpl.
  destruct (Z_lt_dec a_x b_x) as [Hxlt | Hxlt]; [lia |].
  destruct (Z_gt_dec a_x b_x) as [Hxgt | Hxgt]; [lia |].
  destruct (Z_lt_dec a_y b_y) as [Hylt | Hylt]; [lia |].
  destruct (Z_gt_dec a_y b_y) as [Hygt | Hygt]; lia.
Qed.

Lemma proof_of_cmp_xy_return_wit_2 : cmp_xy_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cmp_xy_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_cmp_xy_return_wit_3_split_goal_1 : cmp_xy_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold point_cmp_leftdown.
  simpl.
  destruct (Z_lt_dec a_x b_x) as [Hxlt | Hxlt]; [lia |].
  destruct (Z_gt_dec a_x b_x) as [Hxgt | Hxgt]; [lia |].
  destruct (Z_lt_dec a_y b_y) as [Hylt | Hylt]; lia.
Qed.

Lemma proof_of_cmp_xy_return_wit_3 : cmp_xy_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cmp_xy_return_wit_3_split_goal_1.
Qed.

Lemma proof_of_cmp_xy_return_wit_4_split_goal_1 : cmp_xy_return_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold point_cmp_leftdown.
  simpl.
  destruct (Z_lt_dec a_x b_x) as [Hxlt | Hxlt]; [lia |].
  destruct (Z_gt_dec a_x b_x) as [Hxgt | Hxgt]; lia.
Qed.

Lemma proof_of_cmp_xy_return_wit_4 : cmp_xy_return_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cmp_xy_return_wit_4_split_goal_1.
Qed.

Lemma proof_of_cmp_xy_return_wit_5_split_goal_1 : cmp_xy_return_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold point_cmp_leftdown.
  simpl.
  destruct (Z_lt_dec a_x b_x) as [Hxlt | Hxlt]; lia.
Qed.

Lemma proof_of_cmp_xy_return_wit_5 : cmp_xy_return_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cmp_xy_return_wit_5_split_goal_1.
Qed.

Lemma proof_of_cross_prod_safety_wit_1_split_goal_1 : cross_prod_safety_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold point_bound, Point_Order.point_bound in *.
  nia.
Qed.

Lemma proof_of_cross_prod_safety_wit_1_split_goal_2 : cross_prod_safety_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold point_bound, Point_Order.point_bound in *.
  nia.
Qed.

Lemma proof_of_cross_prod_safety_wit_1 : cross_prod_safety_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_cross_prod_safety_wit_1_split_goal_1 a_x a_y b_x b_y c_x c_y).
  - Goal_apply (proof_of_cross_prod_safety_wit_1_split_goal_2 a_x a_y b_x b_y c_x c_y).
Qed.

Lemma proof_of_cross_prod_safety_wit_2_split_goal_1 : cross_prod_safety_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold point_bound, Point_Order.point_bound in *.
  nia.
Qed.

Lemma proof_of_cross_prod_safety_wit_2_split_goal_2 : cross_prod_safety_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold point_bound, Point_Order.point_bound in *.
  nia.
Qed.

Lemma proof_of_cross_prod_safety_wit_2 : cross_prod_safety_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_cross_prod_safety_wit_2_split_goal_1.
  - Goal_apply proof_of_cross_prod_safety_wit_2_split_goal_2.
Qed.

Lemma proof_of_cross_prod_safety_wit_3_split_goal_1 : cross_prod_safety_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold point_bound, Point_Order.point_bound in *.
  nia.
Qed.

Lemma proof_of_cross_prod_safety_wit_3_split_goal_2 : cross_prod_safety_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold point_bound, Point_Order.point_bound in *.
  nia.
Qed.

Lemma proof_of_cross_prod_safety_wit_3 : cross_prod_safety_wit_3.
Proof.
  aggressive_pre_process.
  + Goal_apply proof_of_cross_prod_safety_wit_3_split_goal_1.
  + Goal_apply proof_of_cross_prod_safety_wit_3_split_goal_2.
Qed.

Lemma proof_of_cross_prod_safety_wit_4_split_goal_1 : cross_prod_safety_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold point_bound, Point_Order.point_bound in *.
  nia.
Qed.

Lemma proof_of_cross_prod_safety_wit_4_split_goal_2 : cross_prod_safety_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold point_bound, Point_Order.point_bound in *.
  nia.
Qed.

Lemma proof_of_cross_prod_safety_wit_4 : cross_prod_safety_wit_4.
Proof.
  aggressive_pre_process.
  + Goal_apply proof_of_cross_prod_safety_wit_4_split_goal_1.
  + Goal_apply proof_of_cross_prod_safety_wit_4_split_goal_2.
Qed.

Lemma proof_of_cross_prod_safety_wit_5_split_goal_1 : cross_prod_safety_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold point_bound, Point_Order.point_bound in *.
  nia.
Qed.

Lemma proof_of_cross_prod_safety_wit_5_split_goal_2 : cross_prod_safety_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold point_bound, Point_Order.point_bound in *.
  nia.
Qed.

Lemma proof_of_cross_prod_safety_wit_5 : cross_prod_safety_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_cross_prod_safety_wit_5_split_goal_1.
  - Goal_apply proof_of_cross_prod_safety_wit_5_split_goal_2.
Qed.

Lemma proof_of_cross_prod_safety_wit_6_split_goal_1 : cross_prod_safety_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold point_bound, Point_Order.point_bound in *.
  nia.
Qed.

Lemma proof_of_cross_prod_safety_wit_6_split_goal_2 : cross_prod_safety_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold point_bound, Point_Order.point_bound in *.
  nia.
Qed.

Lemma proof_of_cross_prod_safety_wit_6 : cross_prod_safety_wit_6.
Proof.
  aggressive_pre_process.
  + Goal_apply proof_of_cross_prod_safety_wit_6_split_goal_1.
  + Goal_apply proof_of_cross_prod_safety_wit_6_split_goal_2.
Qed.

Lemma proof_of_cross_prod_safety_wit_7_split_goal_1 : cross_prod_safety_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold point_bound, Point_Order.point_bound in *.
  nia.
Qed.

Lemma proof_of_cross_prod_safety_wit_7_split_goal_2 : cross_prod_safety_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold point_bound, Point_Order.point_bound in *.
  nia.
Qed.

Lemma proof_of_cross_prod_safety_wit_7 : cross_prod_safety_wit_7.
Proof.
  aggressive_pre_process.
  + Goal_apply proof_of_cross_prod_safety_wit_7_split_goal_1.
  + Goal_apply proof_of_cross_prod_safety_wit_7_split_goal_2.
Qed.

Lemma proof_of_cross_prod_return_wit_1_split_goal_1 : cross_prod_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_cross_prod_return_wit_1 : cross_prod_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cross_prod_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_swap_points_return_wit_1_split_goal_1 : swap_points_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold point_swap.
  repeat rewrite Znth_replace_Znth_Same by (repeat rewrite Zlength_replace_Znth; lia).
  repeat rewrite Znth_replace_Znth_Diff by (repeat rewrite Zlength_replace_Znth; lia).
  repeat rewrite replace_Znth_twice by (repeat rewrite Zlength_replace_Znth; lia).
  repeat rewrite (Znth_indep pts_l i inhabitant default_point) by lia.
  repeat rewrite (Znth_indep pts_l j inhabitant default_point) by lia.
  simpl.
  replace (point_mk (Znth i pts_l default_point).(x)
                    (Znth i pts_l default_point).(y))
    with (Znth i pts_l default_point)
    by (apply point_eq_by_xy; reflexivity).
  replace (point_mk (Znth j pts_l default_point).(x)
                    (Znth j pts_l default_point).(y))
    with (Znth j pts_l default_point)
    by (apply point_eq_by_xy; reflexivity).
  reflexivity.
Qed.

Lemma proof_of_swap_points_return_wit_1 : swap_points_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_swap_points_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_partition_xy_points_entail_wit_1_split_goal_1 : partition_xy_points_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  eapply point_xy_partition_scan_inv_init; eauto; lia.
Qed.

Lemma proof_of_partition_xy_points_entail_wit_1_split_goal_2 : partition_xy_points_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  apply points_in_bound_Znth_point_mk; auto; lia.
Qed.

Lemma proof_of_partition_xy_points_entail_wit_1_split_goal_3 : partition_xy_points_entail_wit_1_split_goal_3.
Proof. LLM_pre_process ltac:(int_auto). Qed.

Lemma proof_of_partition_xy_points_entail_wit_1_split_goal_4 : partition_xy_points_entail_wit_1_split_goal_4.
Proof. LLM_pre_process ltac:(int_auto). Qed.

Lemma proof_of_partition_xy_points_entail_wit_1 : partition_xy_points_entail_wit_1.
Proof.
  aggressive_pre_process.
  + Goal_apply proof_of_partition_xy_points_entail_wit_1_split_goal_1.
  + Goal_apply proof_of_partition_xy_points_entail_wit_1_split_goal_2.
  + Goal_apply proof_of_partition_xy_points_entail_wit_1_split_goal_3.
  + Goal_apply proof_of_partition_xy_points_entail_wit_1_split_goal_4.
Qed.

Lemma proof_of_partition_xy_points_entail_wit_2_1_split_goal_1 : partition_xy_points_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  eapply point_xy_partition_scan_inv_accept_swap; eauto; lia.
Qed.

Lemma proof_of_partition_xy_points_entail_wit_2_1_split_goal_2 : partition_xy_points_entail_wit_2_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  apply points_in_bound_point_swap; auto; lia.
Qed.

Lemma proof_of_partition_xy_points_entail_wit_2_1_split_goal_3 : partition_xy_points_entail_wit_2_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite (Znth_indep (point_swap pts_cur (i + 1) j) high
             inhabitant default_point)
    by (rewrite Zlength_point_swap; lia).
  rewrite point_swap_Znth_other_index by lia.
  rewrite (Znth_indep pts_cur high default_point inhabitant) by lia.
  auto.
Qed.

Lemma proof_of_partition_xy_points_entail_wit_2_1_split_goal_4 : partition_xy_points_entail_wit_2_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite (Znth_indep (point_swap pts_cur (i + 1) j) high
             inhabitant default_point)
    by (rewrite Zlength_point_swap; lia).
  rewrite point_swap_Znth_other_index by lia.
  rewrite (Znth_indep pts_cur high default_point inhabitant) by lia.
  auto.
Qed.

Lemma proof_of_partition_xy_points_entail_wit_2_1_split_goal_5 : partition_xy_points_entail_wit_2_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite Zlength_point_swap; auto.
Qed.

Lemma proof_of_partition_xy_points_entail_wit_2_1 : partition_xy_points_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  + Goal_apply proof_of_partition_xy_points_entail_wit_2_1_split_goal_1.
  + Goal_apply proof_of_partition_xy_points_entail_wit_2_1_split_goal_2.
  + Goal_apply proof_of_partition_xy_points_entail_wit_2_1_split_goal_3.
  + Goal_apply proof_of_partition_xy_points_entail_wit_2_1_split_goal_4.
  + Goal_apply proof_of_partition_xy_points_entail_wit_2_1_split_goal_5.
Qed.

Lemma proof_of_partition_xy_points_entail_wit_2_2_split_goal_1 : partition_xy_points_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  replace (i + 1 + 1) with (j + 1) by lia.
  eapply (point_xy_partition_scan_inv_accept_noswap
            pts_l pts_cur low high (point_mk pivot_x pivot_y)
            i j retval inhabitant); eauto; lia.
Qed.

Lemma proof_of_partition_xy_points_entail_wit_2_2 : partition_xy_points_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_partition_xy_points_entail_wit_2_2_split_goal_1.
Qed.

Lemma proof_of_partition_xy_points_entail_wit_2_3_split_goal_1 : partition_xy_points_entail_wit_2_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  eapply point_xy_partition_scan_inv_reject_step; eauto; lia.
Qed.

Lemma proof_of_partition_xy_points_entail_wit_2_3 : partition_xy_points_entail_wit_2_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_partition_xy_points_entail_wit_2_3_split_goal_1.
Qed.

Lemma proof_of_partition_xy_points_return_wit_1_split_goal_1 : partition_xy_points_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  eapply worker_partition_finish_swap_partitioned; eauto; lia.
Qed.

Lemma proof_of_partition_xy_points_return_wit_1_split_goal_2 : partition_xy_points_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  eapply point_same_outside_range_point_swap_inside.
  - destruct PreH17 as [_ [Hsame _]]. exact Hsame.
  - rewrite PreH1; lia.
  - rewrite PreH1; lia.
  - lia.
  - lia.
Qed.

Lemma proof_of_partition_xy_points_return_wit_1_split_goal_3 : partition_xy_points_return_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  destruct PreH17 as [Hperm _].
  unfold point_permutation in *.
  eapply Permutation_trans with (l' := pts_cur).
  - exact Hperm.
  - apply point_swap_permutation; rewrite PreH1; lia.
Qed.

Lemma proof_of_partition_xy_points_return_wit_1_split_goal_4 : partition_xy_points_return_wit_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  apply points_in_bound_point_swap; auto; rewrite PreH1; lia.
Qed.

Lemma proof_of_partition_xy_points_return_wit_1_split_goal_5 : partition_xy_points_return_wit_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite Zlength_point_swap; lia.
Qed.

Lemma proof_of_partition_xy_points_return_wit_1 : partition_xy_points_return_wit_1.
Proof.
  aggressive_pre_process.
  + Goal_apply proof_of_partition_xy_points_return_wit_1_split_goal_1.
  + Goal_apply proof_of_partition_xy_points_return_wit_1_split_goal_2.
  + Goal_apply proof_of_partition_xy_points_return_wit_1_split_goal_3.
  + Goal_apply proof_of_partition_xy_points_return_wit_1_split_goal_4.
  + Goal_apply proof_of_partition_xy_points_return_wit_1_split_goal_5.
Qed.

Lemma proof_of_partition_xy_points_return_wit_2_split_goal_1 : partition_xy_points_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite <- PreH1 in PreH16.
  eapply (worker_partition_finish_noswap_partitioned
            pts_l pts_cur low (i + 1) i j (point_mk pivot_x pivot_y));
    eauto; lia.
Qed.

Lemma proof_of_partition_xy_points_return_wit_2_split_goal_2 : partition_xy_points_return_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite <- PreH1 in PreH16.
  destruct PreH16 as [_ [Hsame _]]. exact Hsame.
Qed.

Lemma proof_of_partition_xy_points_return_wit_2_split_goal_3 : partition_xy_points_return_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  destruct PreH16 as [Hperm _]. exact Hperm.
Qed.

Lemma proof_of_partition_xy_points_return_wit_2 : partition_xy_points_return_wit_2.
Proof.
  aggressive_pre_process.
  + Goal_apply proof_of_partition_xy_points_return_wit_2_split_goal_1.
  + Goal_apply proof_of_partition_xy_points_return_wit_2_split_goal_2.
  + Goal_apply proof_of_partition_xy_points_return_wit_2_split_goal_3.
Qed.

Lemma proof_of_quicksort_xy_points_return_wit_1_split_goal_1 : quicksort_xy_points_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  eapply point_xy_sorted_range_partition_merge_after_subsorts
    with (base := pts_out) (mid := pts_out_2) (p := retval);
    try eassumption; try lia.
Qed.

Lemma proof_of_quicksort_xy_points_return_wit_1_split_goal_2 : quicksort_xy_points_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  eapply point_same_outside_range_trans.
  - exact PreH18.
  - eapply point_same_outside_range_trans.
    + eapply (point_same_outside_range_weaken
                pts_out pts_out_2 left (retval - 1) left right);
        [lia | lia | exact PreH10].
    + eapply (point_same_outside_range_weaken
                pts_out_2 pts_out_3 (retval + 1) right left right);
        [lia | lia | exact PreH4].
Qed.

Lemma proof_of_quicksort_xy_points_return_wit_1_split_goal_3 : quicksort_xy_points_return_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold point_permutation in *.
  eapply Permutation_trans.
  - exact PreH17.
  - eapply Permutation_trans.
    + exact PreH9.
    + exact PreH3.
Qed.

Lemma proof_of_quicksort_xy_points_return_wit_1 : quicksort_xy_points_return_wit_1.
Proof.
  aggressive_pre_process.
  + Goal_apply proof_of_quicksort_xy_points_return_wit_1_split_goal_1.
  + Goal_apply proof_of_quicksort_xy_points_return_wit_1_split_goal_2.
  + Goal_apply proof_of_quicksort_xy_points_return_wit_1_split_goal_3.
Qed.

Lemma proof_of_quicksort_xy_points_return_wit_2_split_goal_1 : quicksort_xy_points_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  eapply point_xy_sorted_range_partition_merge_after_subsorts
    with (base := pts_out) (mid := pts_out) (p := retval);
    try eassumption; try lia.
  - apply Permutation_refl.
  - apply point_same_outside_range_refl.
  - apply point_xy_sorted_range_degenerate; lia.
Qed.

Lemma proof_of_quicksort_xy_points_return_wit_2_split_goal_2 : quicksort_xy_points_return_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  eapply point_same_outside_range_trans.
  - exact PreH13.
  - eapply (point_same_outside_range_weaken
              pts_out pts_out_2 (retval + 1) right left right);
    [lia | lia | exact PreH4].
Qed.

Lemma proof_of_quicksort_xy_points_return_wit_2_split_goal_3 : quicksort_xy_points_return_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold point_permutation in *.
  eapply Permutation_trans.
  - exact PreH12.
  - exact PreH3.
Qed.

Lemma proof_of_quicksort_xy_points_return_wit_2 : quicksort_xy_points_return_wit_2.
Proof.
  aggressive_pre_process.
  + Goal_apply proof_of_quicksort_xy_points_return_wit_2_split_goal_1.
  + Goal_apply proof_of_quicksort_xy_points_return_wit_2_split_goal_2.
  + Goal_apply proof_of_quicksort_xy_points_return_wit_2_split_goal_3.
Qed.

Lemma proof_of_quicksort_xy_points_return_wit_3_split_goal_1 : quicksort_xy_points_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  eapply point_xy_sorted_range_partition_merge_after_subsorts
    with (base := pts_out) (mid := pts_out_2) (out := pts_out_2) (p := retval);
    try eassumption; try lia.
  - apply Permutation_refl.
  - apply point_same_outside_range_refl.
  - apply point_xy_sorted_range_degenerate; lia.
Qed.

Lemma proof_of_quicksort_xy_points_return_wit_3_split_goal_2 : quicksort_xy_points_return_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  eapply point_same_outside_range_trans.
  - exact PreH13.
  - eapply (point_same_outside_range_weaken
              pts_out pts_out_2 left (retval - 1) left right);
    [lia | lia | exact PreH5].
Qed.

Lemma proof_of_quicksort_xy_points_return_wit_3_split_goal_3 : quicksort_xy_points_return_wit_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold point_permutation in *.
  eapply Permutation_trans.
  - exact PreH12.
  - exact PreH4.
Qed.

Lemma proof_of_quicksort_xy_points_return_wit_3 : quicksort_xy_points_return_wit_3.
Proof.
  aggressive_pre_process.
  + Goal_apply proof_of_quicksort_xy_points_return_wit_3_split_goal_1.
  + Goal_apply proof_of_quicksort_xy_points_return_wit_3_split_goal_2.
  + Goal_apply proof_of_quicksort_xy_points_return_wit_3_split_goal_3.
Qed.

Lemma proof_of_quicksort_xy_points_return_wit_4_split_goal_1 : quicksort_xy_points_return_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  apply point_xy_sorted_range_degenerate; lia.
Qed.

Lemma proof_of_quicksort_xy_points_return_wit_4_split_goal_2 : quicksort_xy_points_return_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  apply point_same_outside_range_refl.
Qed.

Lemma proof_of_quicksort_xy_points_return_wit_4_split_goal_3 : quicksort_xy_points_return_wit_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_quicksort_xy_points_return_wit_4 : quicksort_xy_points_return_wit_4.
Proof.
  aggressive_pre_process.
  + Goal_apply proof_of_quicksort_xy_points_return_wit_4_split_goal_1.
  + Goal_apply proof_of_quicksort_xy_points_return_wit_4_split_goal_2.
  + Goal_apply proof_of_quicksort_xy_points_return_wit_4_split_goal_3.
Qed.
