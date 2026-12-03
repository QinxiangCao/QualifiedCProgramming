From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.convex_hull Require Import graham_scan_dedup_goal.
From SimpleC.EE.Applications_human.convex_hull Require Import graham_scan_dedup_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.convex_hull.convex_hull_lib.
Require Import SimpleC.EE.QCP_demos_LLM.sll_merge_rel_lib.
Local Open Scope monad.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
Local Open Scope sac.

Require Import SimpleC.EE.Applications_human.convex_hull.graham_scan_dedup_proof_manual1.
Require Import SimpleC.EE.Applications_human.convex_hull.graham_scan_dedup_proof_manual2.
Require Import SimpleC.EE.Applications_human.convex_hull.graham_scan_dedup_proof_manual3.

Lemma proof_of_dedup_points_and_find_leftmost_entail_wit_1_split_goal_1 : dedup_points_and_find_leftmost_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold point_dedup_scan_inv, point_no_dup_prefix,
    point_prefix_represents_range.
  repeat split; try lia; try apply Permutation_refl;
    try (intros; lia);
    try (left; reflexivity).
Qed.

Lemma proof_of_dedup_points_and_find_leftmost_entail_wit_1 : dedup_points_and_find_leftmost_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_dedup_points_and_find_leftmost_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_dedup_points_and_find_leftmost_entail_wit_2_split_goal_1 : dedup_points_and_find_leftmost_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto);
    try (unfold point_cmp_leftdown, point_cmp_polar, point_cmp_xy,
      point_mk, point_cross, point_cross_by_value, point_dot_by_value,
      point_at_mid, point_colinear in *; simpl in *);
    try (unfold point_bound, Point_Order.point_bound,
      point_in_bound, Point_Order.point_in_bound, points_in_bound,
      point_polar_cmp_safe_pair, point_same, point_no_dup_prefix,
      point_prefix_has_same, point_dedup_inner_scan_inv,
      point_prefix_represents_range, point_unique_prefix_represents_all,
      point_dedup_scan_inv, point_dedup_result,
      point_dedup_hull_result in *; simpl in *);
    try (repeat match goal with H : _ /\ _ |- _ => destruct H end);
    try (repeat match goal with
    | |- context [Z_lt_dec ?a ?b] => destruct (Z_lt_dec a b); try nia
    | |- context [Z_gt_dec ?a ?b] => destruct (Z_gt_dec a b); try nia
    | H : context [Z_lt_dec ?a ?b] |- _ => destruct (Z_lt_dec a b); try nia
    | H : context [Z_gt_dec ?a ?b] |- _ => destruct (Z_gt_dec a b); try nia
    end);
    try lia; try nia; eauto.
  all: unfold point_dedup_inner_scan_inv.
  all: left; split; [reflexivity | intros; lia].
Qed.

Lemma proof_of_dedup_points_and_find_leftmost_entail_wit_2 : dedup_points_and_find_leftmost_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_dedup_points_and_find_leftmost_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_dedup_points_and_find_leftmost_entail_wit_3_1_split_goal_1 : dedup_points_and_find_leftmost_entail_wit_3_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold point_dedup_inner_scan_inv in *.
  destruct PreH17 as [[Hdup Hnone] | [Hdup Hsame]].
  - left. split; [exact Hdup |].
    intros k Hk Hpt.
    assert (Hcase : k < scan \/ k = scan) by lia.
    destruct Hcase as [Hlt | ->].
    + apply (Hnone k); [lia | exact Hpt].
    + unfold point_same in Hpt.
      destruct Hpt as [Hx _].
      rewrite (Znth_indep pts_cur scan default_point inhabitant) in Hx by lia.
      rewrite (Znth_indep pts_cur read default_point inhabitant) in Hx by lia.
      exact (PreH1 Hx).
  - right. split; assumption.
Qed.

Lemma proof_of_dedup_points_and_find_leftmost_entail_wit_3_1 : dedup_points_and_find_leftmost_entail_wit_3_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_dedup_points_and_find_leftmost_entail_wit_3_1_split_goal_1.
Qed.

Lemma proof_of_dedup_points_and_find_leftmost_entail_wit_3_2_split_goal_1 : dedup_points_and_find_leftmost_entail_wit_3_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold point_dedup_inner_scan_inv in *.
  destruct PreH18 as [[Hdup Hnone] | [Hdup Hsame]].
  - left. split; [exact Hdup |].
    intros k Hk Hpt.
    assert (Hcase : k < scan \/ k = scan) by lia.
    destruct Hcase as [Hlt | ->].
    + apply (Hnone k); [lia | exact Hpt].
    + unfold point_same in Hpt.
      destruct Hpt as [_ Hy].
      rewrite (Znth_indep pts_cur scan default_point inhabitant) in Hy by lia.
      rewrite (Znth_indep pts_cur read default_point inhabitant) in Hy by lia.
      exact (PreH1 Hy).
  - right. split; assumption.
Qed.

Lemma proof_of_dedup_points_and_find_leftmost_entail_wit_3_2 : dedup_points_and_find_leftmost_entail_wit_3_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_dedup_points_and_find_leftmost_entail_wit_3_2_split_goal_1.
Qed.

Lemma proof_of_dedup_points_and_find_leftmost_entail_wit_4_1 : dedup_points_and_find_leftmost_entail_wit_4_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (Hswap_len :
    Zlength (point_swap pts_cur unique_n read) = n).
  {
    rewrite Zlength_point_swap; lia.
  }
  assert (Hread_len : read < Zlength pts_cur) by lia.
  assert (Huniq_len : unique_n < Zlength pts_cur) by lia.
  assert (Hperm_swap :
    point_permutation pts_l (point_swap pts_cur unique_n read)).
  {
    pose proof PreH17 as Hscan_perm.
    unfold point_dedup_scan_inv in Hscan_perm.
    destruct Hscan_perm as [_ [_ [_ [Hperm_cur _]]]].
    eapply Permutation_trans.
    - exact Hperm_cur.
    - apply point_swap_permutation; lia.
  }
  assert (Hbound_swap : points_in_bound (point_swap pts_cur unique_n read)).
  {
    apply points_in_bound_point_swap; [exact PreH16 | lia | lia].
  }
  assert (Hnodup_swap :
    point_no_dup_prefix (point_swap pts_cur unique_n read) (unique_n + 1)).
  {
    eapply point_no_dup_prefix_point_swap_extend_from_inner; eauto; lia.
  }
  assert (Hrepr_swap :
    point_prefix_represents_range (point_swap pts_cur unique_n read)
      (unique_n + 1) (unique_n + 1) (read + 1)).
  {
    eapply point_prefix_represents_range_point_swap_accept; eauto; lia.
  }
  unfold point_dedup_scan_inv in PreH17.
  destruct PreH17 as [Hlen [Huniq_read [Hread_le
    [Hperm [Hnodup [Hrepr Hpiv]]]]]].
  destruct Hpiv as [Hempty | Hleft].
  - Left.
    Exists (point_swap pts_cur unique_n read) pivot_cur.
    split_pure_spatial; [cancel |].
    repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia; eauto.
  - Right.
    assert (Hleft_swap :
      point_leftmost_prefix (point_swap pts_cur unique_n read)
        pivot_cur unique_n).
    {
      eapply point_leftmost_prefix_point_swap_preserve_before; eauto; lia.
    }
    Exists (point_swap pts_cur unique_n read) pivot_cur.
    split_pure_spatial; [cancel |].
    repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia; eauto.
Qed.
Lemma proof_of_dedup_points_and_find_leftmost_entail_wit_4_2 : dedup_points_and_find_leftmost_entail_wit_4_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (Hnodup_next :
    point_no_dup_prefix pts_cur (unique_n + 1)).
  {
    eapply point_no_dup_prefix_extend_from_inner; eauto; lia.
  }
  assert (Hrepr_next :
    point_prefix_represents_range pts_cur
      (unique_n + 1) (unique_n + 1) (read + 1)).
  {
    subst read.
    unfold point_dedup_scan_inv in PreH16.
    destruct PreH16 as [Hlen [Huniq_read [Hread_len
      [Hperm [Hnodup [Hrepr Hpiv]]]]]].
    unfold point_prefix_represents_range in *.
    destruct Hrepr as [Huniq_lo [Hlo_hi Hrepr]].
    repeat split; lia.
  }
  unfold point_dedup_scan_inv in PreH16.
  destruct PreH16 as [Hlen [Huniq_read [Hread_len
    [Hperm [Hnodup [Hrepr Hpiv]]]]]].
  destruct Hpiv as [Hempty | Hleft].
  - Left.
    Exists pts_cur pivot_cur.
    split_pure_spatial; [cancel |].
    repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia; eauto.
  - Right.
    Exists pts_cur pivot_cur.
    split_pure_spatial; [cancel |].
    repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia; eauto.
Qed.

Lemma proof_of_dedup_points_and_find_leftmost_entail_wit_5_1_split_goal_1 : dedup_points_and_find_leftmost_entail_wit_5_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  eapply point_dedup_accept_transition_scan_inv; eauto; try lia.
  - subst unique_n. exact PreH14.
  - subst unique_n. exact PreH15.
  - subst unique_n. apply point_leftmost_prefix_init; lia.
Qed.

Lemma proof_of_dedup_points_and_find_leftmost_entail_wit_5_1 : dedup_points_and_find_leftmost_entail_wit_5_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_dedup_points_and_find_leftmost_entail_wit_5_1_split_goal_1.
Qed.

Lemma proof_of_dedup_points_and_find_leftmost_entail_wit_5_2_split_goal_1 : dedup_points_and_find_leftmost_entail_wit_5_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  eapply point_dedup_accept_transition_scan_inv; eauto; try lia.
  - subst unique_n. exact PreH14.
  - subst unique_n. exact PreH15.
  - subst unique_n. apply point_leftmost_prefix_init; lia.
Qed.

Lemma proof_of_dedup_points_and_find_leftmost_entail_wit_5_2 : dedup_points_and_find_leftmost_entail_wit_5_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_dedup_points_and_find_leftmost_entail_wit_5_2_split_goal_1.
Qed.

Lemma proof_of_dedup_points_and_find_leftmost_entail_wit_5_3_split_goal_1 : dedup_points_and_find_leftmost_entail_wit_5_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  eapply point_dedup_accept_transition_scan_inv; eauto; try lia.
  eapply point_leftmost_prefix_step_update; eauto; try lia.
  apply point_cmp_leftdown_lt_point_leftdown.
  repeat rewrite (Znth_indep pts_cur unique_n default_point inhabitant) by lia.
  repeat rewrite (Znth_indep pts_cur pivot_cur default_point inhabitant) by lia.
  rewrite PreH2 in PreH1.
  repeat rewrite (Znth_indep pts_cur unique_n default_point inhabitant) in PreH1 by lia.
  repeat rewrite (Znth_indep pts_cur pivot_cur default_point inhabitant) in PreH1 by lia.
  repeat rewrite point_mk_eta in PreH1.
  lia.
Qed.

Lemma proof_of_dedup_points_and_find_leftmost_entail_wit_5_3 : dedup_points_and_find_leftmost_entail_wit_5_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_dedup_points_and_find_leftmost_entail_wit_5_3_split_goal_1.
Qed.

Lemma proof_of_dedup_points_and_find_leftmost_entail_wit_5_4_split_goal_1 : dedup_points_and_find_leftmost_entail_wit_5_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  eapply point_dedup_accept_transition_scan_inv; eauto; try lia.
  eapply point_leftmost_prefix_step_keep; eauto; try lia.
  apply point_cmp_leftdown_nonneg_point_leftdown_flip.
  repeat rewrite (Znth_indep pts_cur unique_n default_point inhabitant) by lia.
  repeat rewrite (Znth_indep pts_cur pivot_cur default_point inhabitant) by lia.
  rewrite PreH2 in PreH1.
  repeat rewrite (Znth_indep pts_cur unique_n default_point inhabitant) in PreH1 by lia.
  repeat rewrite (Znth_indep pts_cur pivot_cur default_point inhabitant) in PreH1 by lia.
  repeat rewrite point_mk_eta in PreH1.
  lia.
Qed.

Lemma proof_of_dedup_points_and_find_leftmost_entail_wit_5_4 : dedup_points_and_find_leftmost_entail_wit_5_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_dedup_points_and_find_leftmost_entail_wit_5_4_split_goal_1.
Qed.

Lemma proof_of_dedup_points_and_find_leftmost_entail_wit_5_5_split_goal_1 : dedup_points_and_find_leftmost_entail_wit_5_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  eapply point_dedup_duplicate_seen_advance_scan_inv; eauto; lia.
Qed.

Lemma proof_of_dedup_points_and_find_leftmost_entail_wit_5_5 : dedup_points_and_find_leftmost_entail_wit_5_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_dedup_points_and_find_leftmost_entail_wit_5_5_split_goal_1.
Qed.

Lemma proof_of_dedup_points_and_find_leftmost_entail_wit_5_6_split_goal_1 : dedup_points_and_find_leftmost_entail_wit_5_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hsame :
    point_same (Znth scan pts_cur default_point)
      (Znth read pts_cur default_point)).
  {
    unfold point_same.
    split.
    - rewrite (Znth_indep pts_cur scan default_point inhabitant) by lia.
      rewrite (Znth_indep pts_cur read default_point inhabitant) by lia.
      exact PreH2.
    - rewrite (Znth_indep pts_cur scan default_point inhabitant) by lia.
      rewrite (Znth_indep pts_cur read default_point inhabitant) by lia.
      exact PreH1.
  }
  eapply point_dedup_duplicate_advance_scan_inv; eauto; lia.
Qed.

Lemma proof_of_dedup_points_and_find_leftmost_entail_wit_5_6 : dedup_points_and_find_leftmost_entail_wit_5_6.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_dedup_points_and_find_leftmost_entail_wit_5_6_split_goal_1.
Qed.

Lemma proof_of_dedup_points_and_find_leftmost_return_wit_1_split_goal_1 : dedup_points_and_find_leftmost_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  pose proof (point_dedup_scan_inv_finish_result
    pts_l pts_cur read unique_n pivot_cur PreH13) as [Hresult _];
    try lia.
  exact Hresult.
Qed.

Lemma proof_of_dedup_points_and_find_leftmost_return_wit_1_split_goal_2 : dedup_points_and_find_leftmost_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  pose proof (point_dedup_scan_inv_finish_result
    pts_l pts_cur read unique_n pivot_cur PreH13) as [_ [Hpiv _]];
    try lia.
Qed.

Lemma proof_of_dedup_points_and_find_leftmost_return_wit_1_split_goal_3 : dedup_points_and_find_leftmost_return_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  pose proof (point_dedup_scan_inv_finish_result
    pts_l pts_cur read unique_n pivot_cur PreH13) as [_ [_ H1le]];
    try lia.
Qed.

Lemma proof_of_dedup_points_and_find_leftmost_return_wit_1 : dedup_points_and_find_leftmost_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dedup_points_and_find_leftmost_return_wit_1_split_goal_1.
  - Goal_apply proof_of_dedup_points_and_find_leftmost_return_wit_1_split_goal_2.
  - Goal_apply proof_of_dedup_points_and_find_leftmost_return_wit_1_split_goal_3.
Qed.

