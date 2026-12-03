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


Lemma proof_of_leftdown_dedup_return_wit_1_split_goal_1 : leftdown_dedup_return_wit_1_split_goal_1.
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
Qed.

Lemma proof_of_leftdown_dedup_return_wit_1 : leftdown_dedup_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_leftdown_dedup_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_leftdown_dedup_return_wit_2_split_goal_1 : leftdown_dedup_return_wit_2_split_goal_1.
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
Qed.

Lemma proof_of_leftdown_dedup_return_wit_2 : leftdown_dedup_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_leftdown_dedup_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_leftdown_dedup_return_wit_3_split_goal_1 : leftdown_dedup_return_wit_3_split_goal_1.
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
Qed.

Lemma proof_of_leftdown_dedup_return_wit_3 : leftdown_dedup_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_leftdown_dedup_return_wit_3_split_goal_1.
Qed.

Lemma proof_of_leftdown_dedup_return_wit_4_split_goal_1 : leftdown_dedup_return_wit_4_split_goal_1.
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
Qed.

Lemma proof_of_leftdown_dedup_return_wit_4 : leftdown_dedup_return_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_leftdown_dedup_return_wit_4_split_goal_1.
Qed.

Lemma proof_of_leftdown_dedup_return_wit_5_split_goal_1 : leftdown_dedup_return_wit_5_split_goal_1.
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
Qed.

Lemma proof_of_leftdown_dedup_return_wit_5 : leftdown_dedup_return_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_leftdown_dedup_return_wit_5_split_goal_1.
Qed.

Lemma proof_of_cross_prod_safety_wit_1_split_goal_1 : cross_prod_safety_wit_1_split_goal_1.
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
Qed.

Lemma proof_of_cross_prod_safety_wit_1_split_goal_2 : cross_prod_safety_wit_1_split_goal_2.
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
Qed.

Lemma proof_of_cross_prod_safety_wit_1 : cross_prod_safety_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_cross_prod_safety_wit_1_split_goal_1.
  - Goal_apply proof_of_cross_prod_safety_wit_1_split_goal_2.
Qed.

Lemma proof_of_cross_prod_safety_wit_2_split_goal_1 : cross_prod_safety_wit_2_split_goal_1.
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
Qed.

Lemma proof_of_cross_prod_safety_wit_2_split_goal_2 : cross_prod_safety_wit_2_split_goal_2.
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
Qed.

Lemma proof_of_cross_prod_safety_wit_2 : cross_prod_safety_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_cross_prod_safety_wit_2_split_goal_1.
  - Goal_apply proof_of_cross_prod_safety_wit_2_split_goal_2.
Qed.

Lemma proof_of_cross_prod_safety_wit_3_split_goal_1 : cross_prod_safety_wit_3_split_goal_1.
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
Qed.

Lemma proof_of_cross_prod_safety_wit_3_split_goal_2 : cross_prod_safety_wit_3_split_goal_2.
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
Qed.

Lemma proof_of_cross_prod_safety_wit_3 : cross_prod_safety_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_cross_prod_safety_wit_3_split_goal_1.
  - Goal_apply proof_of_cross_prod_safety_wit_3_split_goal_2.
Qed.

Lemma proof_of_cross_prod_safety_wit_4_split_goal_1 : cross_prod_safety_wit_4_split_goal_1.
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
Qed.

Lemma proof_of_cross_prod_safety_wit_4_split_goal_2 : cross_prod_safety_wit_4_split_goal_2.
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
Qed.

Lemma proof_of_cross_prod_safety_wit_4 : cross_prod_safety_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_cross_prod_safety_wit_4_split_goal_1.
  - Goal_apply proof_of_cross_prod_safety_wit_4_split_goal_2.
Qed.

Lemma proof_of_cross_prod_safety_wit_5_split_goal_1 : cross_prod_safety_wit_5_split_goal_1.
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
Qed.

Lemma proof_of_cross_prod_safety_wit_5_split_goal_2 : cross_prod_safety_wit_5_split_goal_2.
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
Qed.

Lemma proof_of_cross_prod_safety_wit_5 : cross_prod_safety_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_cross_prod_safety_wit_5_split_goal_1.
  - Goal_apply proof_of_cross_prod_safety_wit_5_split_goal_2.
Qed.

Lemma proof_of_cross_prod_safety_wit_6_split_goal_1 : cross_prod_safety_wit_6_split_goal_1.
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
Qed.

Lemma proof_of_cross_prod_safety_wit_6_split_goal_2 : cross_prod_safety_wit_6_split_goal_2.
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
Qed.

Lemma proof_of_cross_prod_safety_wit_6 : cross_prod_safety_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_cross_prod_safety_wit_6_split_goal_1.
  - Goal_apply proof_of_cross_prod_safety_wit_6_split_goal_2.
Qed.

Lemma proof_of_cross_prod_safety_wit_7_split_goal_1 : cross_prod_safety_wit_7_split_goal_1.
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
Qed.

Lemma proof_of_cross_prod_safety_wit_7_split_goal_2 : cross_prod_safety_wit_7_split_goal_2.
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
Qed.

Lemma proof_of_cross_prod_safety_wit_7 : cross_prod_safety_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_cross_prod_safety_wit_7_split_goal_1.
  - Goal_apply proof_of_cross_prod_safety_wit_7_split_goal_2.
Qed.

Lemma proof_of_cross_prod_return_wit_1_split_goal_1 : cross_prod_return_wit_1_split_goal_1.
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
Qed.

Lemma proof_of_cross_prod_return_wit_1 : cross_prod_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cross_prod_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_dot_prod_safety_wit_1_split_goal_1 : dot_prod_safety_wit_1_split_goal_1.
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
Qed.

Lemma proof_of_dot_prod_safety_wit_1_split_goal_2 : dot_prod_safety_wit_1_split_goal_2.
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
Qed.

Lemma proof_of_dot_prod_safety_wit_1 : dot_prod_safety_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dot_prod_safety_wit_1_split_goal_1.
  - Goal_apply proof_of_dot_prod_safety_wit_1_split_goal_2.
Qed.

Lemma proof_of_dot_prod_safety_wit_2_split_goal_1 : dot_prod_safety_wit_2_split_goal_1.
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
Qed.

Lemma proof_of_dot_prod_safety_wit_2_split_goal_2 : dot_prod_safety_wit_2_split_goal_2.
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
Qed.

Lemma proof_of_dot_prod_safety_wit_2 : dot_prod_safety_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dot_prod_safety_wit_2_split_goal_1.
  - Goal_apply proof_of_dot_prod_safety_wit_2_split_goal_2.
Qed.

Lemma proof_of_dot_prod_safety_wit_3_split_goal_1 : dot_prod_safety_wit_3_split_goal_1.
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
Qed.

Lemma proof_of_dot_prod_safety_wit_3_split_goal_2 : dot_prod_safety_wit_3_split_goal_2.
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
Qed.

Lemma proof_of_dot_prod_safety_wit_3 : dot_prod_safety_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dot_prod_safety_wit_3_split_goal_1.
  - Goal_apply proof_of_dot_prod_safety_wit_3_split_goal_2.
Qed.

Lemma proof_of_dot_prod_safety_wit_4_split_goal_1 : dot_prod_safety_wit_4_split_goal_1.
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
Qed.

Lemma proof_of_dot_prod_safety_wit_4_split_goal_2 : dot_prod_safety_wit_4_split_goal_2.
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
Qed.

Lemma proof_of_dot_prod_safety_wit_4 : dot_prod_safety_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dot_prod_safety_wit_4_split_goal_1.
  - Goal_apply proof_of_dot_prod_safety_wit_4_split_goal_2.
Qed.

Lemma proof_of_dot_prod_safety_wit_5_split_goal_1 : dot_prod_safety_wit_5_split_goal_1.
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
Qed.

Lemma proof_of_dot_prod_safety_wit_5_split_goal_2 : dot_prod_safety_wit_5_split_goal_2.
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
Qed.

Lemma proof_of_dot_prod_safety_wit_5 : dot_prod_safety_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dot_prod_safety_wit_5_split_goal_1.
  - Goal_apply proof_of_dot_prod_safety_wit_5_split_goal_2.
Qed.

Lemma proof_of_dot_prod_safety_wit_6_split_goal_1 : dot_prod_safety_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto); unfold point_bound, Point_Order.point_bound in *; lia.
Qed.

Lemma proof_of_dot_prod_safety_wit_6_split_goal_2 : dot_prod_safety_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto); unfold point_bound, Point_Order.point_bound in *; lia.
Qed.

Lemma proof_of_dot_prod_safety_wit_6 : dot_prod_safety_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dot_prod_safety_wit_6_split_goal_1.
  - Goal_apply proof_of_dot_prod_safety_wit_6_split_goal_2.
Qed.

Lemma proof_of_dot_prod_safety_wit_7_split_goal_1 : dot_prod_safety_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto); unfold point_bound, Point_Order.point_bound in *; lia.
Qed.

Lemma proof_of_dot_prod_safety_wit_7_split_goal_2 : dot_prod_safety_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto); unfold point_bound, Point_Order.point_bound in *; lia.
Qed.

Lemma proof_of_dot_prod_safety_wit_7 : dot_prod_safety_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dot_prod_safety_wit_7_split_goal_1.
  - Goal_apply proof_of_dot_prod_safety_wit_7_split_goal_2.
Qed.

Lemma proof_of_dot_prod_return_wit_1_split_goal_1 : dot_prod_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(reflexivity); reflexivity.
Qed.

Lemma proof_of_dot_prod_return_wit_1 : dot_prod_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_dot_prod_return_wit_1_split_goal_1.
Qed.

