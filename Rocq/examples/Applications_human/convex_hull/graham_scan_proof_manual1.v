From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.convex_hull Require Import graham_scan_goal.
From SimpleC.EE.Applications_human.convex_hull Require Import graham_scan_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.convex_hull.convex_hull_lib.
Require Import SimpleC.EE.QCP_demos_LLM.sll_merge_rel_lib.
Local Open Scope monad.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
Local Open Scope sac.

Lemma proof_of_leftdown_return_wit_1_split_goal_1 : leftdown_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold point_cmp_leftdown, point_mk.
  simpl.
  repeat match goal with
  | |- context [Z_lt_dec ?a ?b] => destruct (Z_lt_dec a b); try nia
  | |- context [Z_gt_dec ?a ?b] => destruct (Z_gt_dec a b); try nia
  end.
Qed.

Lemma proof_of_leftdown_return_wit_1 : leftdown_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_leftdown_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_leftdown_return_wit_2_split_goal_1 : leftdown_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold point_cmp_leftdown, point_mk.
  simpl.
  repeat match goal with
  | |- context [Z_lt_dec ?a ?b] => destruct (Z_lt_dec a b); try nia
  | |- context [Z_gt_dec ?a ?b] => destruct (Z_gt_dec a b); try nia
  end.
Qed.

Lemma proof_of_leftdown_return_wit_2 : leftdown_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_leftdown_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_leftdown_return_wit_3_split_goal_1 : leftdown_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold point_cmp_leftdown, point_mk.
  simpl.
  repeat match goal with
  | |- context [Z_lt_dec ?a ?b] => destruct (Z_lt_dec a b); try nia
  | |- context [Z_gt_dec ?a ?b] => destruct (Z_gt_dec a b); try nia
  end.
Qed.

Lemma proof_of_leftdown_return_wit_3 : leftdown_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_leftdown_return_wit_3_split_goal_1.
Qed.

Lemma proof_of_leftdown_return_wit_4_split_goal_1 : leftdown_return_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold point_cmp_leftdown, point_mk.
  simpl.
  repeat match goal with
  | |- context [Z_lt_dec ?a ?b] => destruct (Z_lt_dec a b); try nia
  | |- context [Z_gt_dec ?a ?b] => destruct (Z_gt_dec a b); try nia
  end.
Qed.

Lemma proof_of_leftdown_return_wit_4 : leftdown_return_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_leftdown_return_wit_4_split_goal_1.
Qed.

Lemma proof_of_leftdown_return_wit_5_split_goal_1 : leftdown_return_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold point_cmp_leftdown, point_mk.
  simpl.
  repeat match goal with
  | |- context [Z_lt_dec ?a ?b] => destruct (Z_lt_dec a b); try nia
  | |- context [Z_gt_dec ?a ?b] => destruct (Z_gt_dec a b); try nia
  end.
Qed.

Lemma proof_of_leftdown_return_wit_5 : leftdown_return_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_leftdown_return_wit_5_split_goal_1.
Qed.

Lemma proof_of_cross_prod_safety_wit_1_split_goal_1 : cross_prod_safety_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold point_bound, Point_Order.point_bound in *; simpl in *.
  assert (-20000 <= b_x - a_x <= 20000); [lia |].
  assert (-20000 <= c_y - a_y <= 20000); [lia |].
  assert (-20000 <= b_y - a_y <= 20000); [lia |].
  assert (-20000 <= c_x - a_x <= 20000); [lia |].
  assert (-400000000 <=
      (b_x - a_x) * (c_y - a_y) <= 400000000);
    [destruct (Z_le_gt_dec 0 (b_x - a_x));
     destruct (Z_le_gt_dec 0 (c_y - a_y)); nia |].
  assert (-400000000 <=
      (b_y - a_y) * (c_x - a_x) <= 400000000);
    [destruct (Z_le_gt_dec 0 (b_y - a_y));
     destruct (Z_le_gt_dec 0 (c_x - a_x)); nia |].
  lia.
Qed.

Lemma proof_of_cross_prod_safety_wit_1_split_goal_2 : cross_prod_safety_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold point_bound, Point_Order.point_bound in *; simpl in *.
  assert (-20000 <= b_x - a_x <= 20000); [lia |].
  assert (-20000 <= c_y - a_y <= 20000); [lia |].
  assert (-20000 <= b_y - a_y <= 20000); [lia |].
  assert (-20000 <= c_x - a_x <= 20000); [lia |].
  assert (-400000000 <=
      (b_x - a_x) * (c_y - a_y) <= 400000000);
    [destruct (Z_le_gt_dec 0 (b_x - a_x));
     destruct (Z_le_gt_dec 0 (c_y - a_y)); nia |].
  assert (-400000000 <=
      (b_y - a_y) * (c_x - a_x) <= 400000000);
    [destruct (Z_le_gt_dec 0 (b_y - a_y));
     destruct (Z_le_gt_dec 0 (c_x - a_x)); nia |].
  lia.
Qed.

Lemma proof_of_cross_prod_safety_wit_1 : cross_prod_safety_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_cross_prod_safety_wit_1_split_goal_1.
  - Goal_apply proof_of_cross_prod_safety_wit_1_split_goal_2.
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
  + Goal_apply proof_of_cross_prod_safety_wit_2_split_goal_1.
  + Goal_apply proof_of_cross_prod_safety_wit_2_split_goal_2.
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
  + Goal_apply proof_of_cross_prod_safety_wit_5_split_goal_1.
  + Goal_apply proof_of_cross_prod_safety_wit_5_split_goal_2.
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
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold point_bound, Point_Order.point_bound in *; simpl in *.
  assert (-20000 <= b_x - a_x <= 20000); [lia |].
  assert (-20000 <= c_x - a_x <= 20000); [lia |].
  assert (-20000 <= b_y - a_y <= 20000); [lia |].
  assert (-20000 <= c_y - a_y <= 20000); [lia |].
  assert (-400000000 <=
      (b_x - a_x) * (c_x - a_x) <= 400000000);
    [destruct (Z_le_gt_dec 0 (b_x - a_x));
     destruct (Z_le_gt_dec 0 (c_x - a_x)); nia |].
  assert (-400000000 <=
      (b_y - a_y) * (c_y - a_y) <= 400000000);
    [destruct (Z_le_gt_dec 0 (b_y - a_y));
     destruct (Z_le_gt_dec 0 (c_y - a_y)); nia |].
  lia.
Qed.

Lemma proof_of_dot_prod_safety_wit_1_split_goal_2 : dot_prod_safety_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold point_bound, Point_Order.point_bound in *; simpl in *.
  assert (-20000 <= b_x - a_x <= 20000); [lia |].
  assert (-20000 <= c_x - a_x <= 20000); [lia |].
  assert (-20000 <= b_y - a_y <= 20000); [lia |].
  assert (-20000 <= c_y - a_y <= 20000); [lia |].
  assert (-400000000 <=
      (b_x - a_x) * (c_x - a_x) <= 400000000);
    [destruct (Z_le_gt_dec 0 (b_x - a_x));
     destruct (Z_le_gt_dec 0 (c_x - a_x)); nia |].
  assert (-400000000 <=
      (b_y - a_y) * (c_y - a_y) <= 400000000);
    [destruct (Z_le_gt_dec 0 (b_y - a_y));
     destruct (Z_le_gt_dec 0 (c_y - a_y)); nia |].
  lia.
Qed.

Lemma proof_of_dot_prod_safety_wit_1 : dot_prod_safety_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dot_prod_safety_wit_1_split_goal_1.
  - Goal_apply proof_of_dot_prod_safety_wit_1_split_goal_2.
Qed.

Lemma proof_of_dot_prod_safety_wit_2_split_goal_1 : dot_prod_safety_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold point_bound, Point_Order.point_bound in *; simpl in *.
  assert (-20000 <= b_y - a_y <= 20000); [lia |].
  assert (-20000 <= c_y - a_y <= 20000); [lia |].
  assert (-400000000 <=
      (b_y - a_y) * (c_y - a_y) <= 400000000);
    [destruct (Z_le_gt_dec 0 (b_y - a_y));
     destruct (Z_le_gt_dec 0 (c_y - a_y)); nia |].
  lia.
Qed.

Lemma proof_of_dot_prod_safety_wit_2_split_goal_2 : dot_prod_safety_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold point_bound, Point_Order.point_bound in *; simpl in *.
  assert (-20000 <= b_y - a_y <= 20000); [lia |].
  assert (-20000 <= c_y - a_y <= 20000); [lia |].
  assert (-400000000 <=
      (b_y - a_y) * (c_y - a_y) <= 400000000);
    [destruct (Z_le_gt_dec 0 (b_y - a_y));
     destruct (Z_le_gt_dec 0 (c_y - a_y)); nia |].
  lia.
Qed.

Lemma proof_of_dot_prod_safety_wit_2 : dot_prod_safety_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dot_prod_safety_wit_2_split_goal_1.
  - Goal_apply proof_of_dot_prod_safety_wit_2_split_goal_2.
Qed.

Lemma proof_of_dot_prod_safety_wit_3_split_goal_1 : dot_prod_safety_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold point_bound, Point_Order.point_bound in *; simpl in *; lia.
Qed.

Lemma proof_of_dot_prod_safety_wit_3_split_goal_2 : dot_prod_safety_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold point_bound, Point_Order.point_bound in *; simpl in *; lia.
Qed.

Lemma proof_of_dot_prod_safety_wit_3 : dot_prod_safety_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dot_prod_safety_wit_3_split_goal_1.
  - Goal_apply proof_of_dot_prod_safety_wit_3_split_goal_2.
Qed.

Lemma proof_of_dot_prod_safety_wit_4_split_goal_1 : dot_prod_safety_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold point_bound, Point_Order.point_bound in *; simpl in *; lia.
Qed.

Lemma proof_of_dot_prod_safety_wit_4_split_goal_2 : dot_prod_safety_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold point_bound, Point_Order.point_bound in *; simpl in *; lia.
Qed.

Lemma proof_of_dot_prod_safety_wit_4 : dot_prod_safety_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dot_prod_safety_wit_4_split_goal_1.
  - Goal_apply proof_of_dot_prod_safety_wit_4_split_goal_2.
Qed.

Lemma proof_of_dot_prod_safety_wit_5_split_goal_1 : dot_prod_safety_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold point_bound, Point_Order.point_bound in *; simpl in *.
  assert (-20000 <= b_x - a_x <= 20000); [lia |].
  assert (-20000 <= c_x - a_x <= 20000); [lia |].
  assert (-400000000 <=
      (b_x - a_x) * (c_x - a_x) <= 400000000);
    [destruct (Z_le_gt_dec 0 (b_x - a_x));
     destruct (Z_le_gt_dec 0 (c_x - a_x)); nia |].
  lia.
Qed.

Lemma proof_of_dot_prod_safety_wit_5_split_goal_2 : dot_prod_safety_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold point_bound, Point_Order.point_bound in *; simpl in *.
  assert (-20000 <= b_x - a_x <= 20000); [lia |].
  assert (-20000 <= c_x - a_x <= 20000); [lia |].
  assert (-400000000 <=
      (b_x - a_x) * (c_x - a_x) <= 400000000);
    [destruct (Z_le_gt_dec 0 (b_x - a_x));
     destruct (Z_le_gt_dec 0 (c_x - a_x)); nia |].
  lia.
Qed.

Lemma proof_of_dot_prod_safety_wit_5 : dot_prod_safety_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dot_prod_safety_wit_5_split_goal_1.
  - Goal_apply proof_of_dot_prod_safety_wit_5_split_goal_2.
Qed.

Lemma proof_of_dot_prod_safety_wit_6_split_goal_1 : dot_prod_safety_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold point_bound, Point_Order.point_bound in *; simpl in *; lia.
Qed.

Lemma proof_of_dot_prod_safety_wit_6_split_goal_2 : dot_prod_safety_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold point_bound, Point_Order.point_bound in *; simpl in *; lia.
Qed.

Lemma proof_of_dot_prod_safety_wit_6 : dot_prod_safety_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dot_prod_safety_wit_6_split_goal_1.
  - Goal_apply proof_of_dot_prod_safety_wit_6_split_goal_2.
Qed.

Lemma proof_of_dot_prod_safety_wit_7_split_goal_1 : dot_prod_safety_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold point_bound, Point_Order.point_bound in *; simpl in *; lia.
Qed.

Lemma proof_of_dot_prod_safety_wit_7_split_goal_2 : dot_prod_safety_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold point_bound, Point_Order.point_bound in *; simpl in *; lia.
Qed.

Lemma proof_of_dot_prod_safety_wit_7 : dot_prod_safety_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dot_prod_safety_wit_7_split_goal_1.
  - Goal_apply proof_of_dot_prod_safety_wit_7_split_goal_2.
Qed.

Lemma proof_of_dot_prod_return_wit_1_split_goal_1 : dot_prod_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_dot_prod_return_wit_1 : dot_prod_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dot_prod_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_cmp_polar_safety_wit_6_split_goal_1 : cmp_polar_safety_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold point_in_bound, Point_Order.point_in_bound,
    point_mk, point_bound, Point_Order.point_bound in *; simpl in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  assert (-20000 <= b_x - a_x <= 20000); [lia |].
  assert (-20000 <= gp_x - a_x <= 20000); [lia |].
  assert (-20000 <= b_y - a_y <= 20000); [lia |].
  assert (-20000 <= gp_y - a_y <= 20000); [lia |].
  assert (-400000000 <=
      (b_x - a_x) * (gp_x - a_x) <= 400000000);
    [destruct (Z_le_gt_dec 0 (b_x - a_x));
     destruct (Z_le_gt_dec 0 (gp_x - a_x)); nia |].
  assert (-400000000 <=
      (b_y - a_y) * (gp_y - a_y) <= 400000000);
    [destruct (Z_le_gt_dec 0 (b_y - a_y));
     destruct (Z_le_gt_dec 0 (gp_y - a_y)); nia |].
  lia.
Qed.

Lemma proof_of_cmp_polar_safety_wit_6_split_goal_2 : cmp_polar_safety_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold point_in_bound, Point_Order.point_in_bound,
    point_mk, point_bound, Point_Order.point_bound in *; simpl in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  assert (-20000 <= b_x - a_x <= 20000); [lia |].
  assert (-20000 <= gp_x - a_x <= 20000); [lia |].
  assert (-20000 <= b_y - a_y <= 20000); [lia |].
  assert (-20000 <= gp_y - a_y <= 20000); [lia |].
  assert (-400000000 <=
      (b_x - a_x) * (gp_x - a_x) <= 400000000);
    [destruct (Z_le_gt_dec 0 (b_x - a_x));
     destruct (Z_le_gt_dec 0 (gp_x - a_x)); nia |].
  assert (-400000000 <=
      (b_y - a_y) * (gp_y - a_y) <= 400000000);
    [destruct (Z_le_gt_dec 0 (b_y - a_y));
     destruct (Z_le_gt_dec 0 (gp_y - a_y)); nia |].
  lia.
Qed.

Lemma proof_of_cmp_polar_safety_wit_6 : cmp_polar_safety_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_cmp_polar_safety_wit_6_split_goal_1.
  - Goal_apply proof_of_cmp_polar_safety_wit_6_split_goal_2.
Qed.

Lemma proof_of_cmp_polar_safety_wit_7_split_goal_1 : cmp_polar_safety_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold point_in_bound, Point_Order.point_in_bound,
    point_mk, point_bound, Point_Order.point_bound in *; simpl in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  assert (-20000 <= b_y - a_y <= 20000); [lia |].
  assert (-20000 <= gp_y - a_y <= 20000); [lia |].
  assert (-400000000 <=
      (b_y - a_y) * (gp_y - a_y) <= 400000000);
    [destruct (Z_le_gt_dec 0 (b_y - a_y));
     destruct (Z_le_gt_dec 0 (gp_y - a_y)); nia |].
  lia.
Qed.

Lemma proof_of_cmp_polar_safety_wit_7_split_goal_2 : cmp_polar_safety_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold point_in_bound, Point_Order.point_in_bound,
    point_mk, point_bound, Point_Order.point_bound in *; simpl in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  assert (-20000 <= b_y - a_y <= 20000); [lia |].
  assert (-20000 <= gp_y - a_y <= 20000); [lia |].
  assert (-400000000 <=
      (b_y - a_y) * (gp_y - a_y) <= 400000000);
    [destruct (Z_le_gt_dec 0 (b_y - a_y));
     destruct (Z_le_gt_dec 0 (gp_y - a_y)); nia |].
  lia.
Qed.

Lemma proof_of_cmp_polar_safety_wit_7 : cmp_polar_safety_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_cmp_polar_safety_wit_7_split_goal_1.
  - Goal_apply proof_of_cmp_polar_safety_wit_7_split_goal_2.
Qed.

Lemma proof_of_cmp_polar_safety_wit_8_split_goal_1 : cmp_polar_safety_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold point_in_bound, Point_Order.point_in_bound,
    point_mk, point_bound, Point_Order.point_bound in *; simpl in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  lia.
Qed.

Lemma proof_of_cmp_polar_safety_wit_8_split_goal_2 : cmp_polar_safety_wit_8_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold point_in_bound, Point_Order.point_in_bound,
    point_mk, point_bound, Point_Order.point_bound in *; simpl in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  lia.
Qed.

Lemma proof_of_cmp_polar_safety_wit_8 : cmp_polar_safety_wit_8.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_cmp_polar_safety_wit_8_split_goal_1.
  - Goal_apply proof_of_cmp_polar_safety_wit_8_split_goal_2.
Qed.

Lemma proof_of_cmp_polar_safety_wit_9_split_goal_1 : cmp_polar_safety_wit_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold point_in_bound, Point_Order.point_in_bound,
    point_mk, point_bound, Point_Order.point_bound in *; simpl in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  lia.
Qed.

Lemma proof_of_cmp_polar_safety_wit_9_split_goal_2 : cmp_polar_safety_wit_9_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold point_in_bound, Point_Order.point_in_bound,
    point_mk, point_bound, Point_Order.point_bound in *; simpl in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  lia.
Qed.

Lemma proof_of_cmp_polar_safety_wit_9 : cmp_polar_safety_wit_9.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_cmp_polar_safety_wit_9_split_goal_1.
  - Goal_apply proof_of_cmp_polar_safety_wit_9_split_goal_2.
Qed.

Lemma proof_of_cmp_polar_safety_wit_10_split_goal_1 : cmp_polar_safety_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold point_in_bound, Point_Order.point_in_bound,
    point_mk, point_bound, Point_Order.point_bound in *; simpl in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  assert (-20000 <= b_x - a_x <= 20000); [lia |].
  assert (-20000 <= gp_x - a_x <= 20000); [lia |].
  assert (-400000000 <=
      (b_x - a_x) * (gp_x - a_x) <= 400000000);
    [destruct (Z_le_gt_dec 0 (b_x - a_x));
     destruct (Z_le_gt_dec 0 (gp_x - a_x)); nia |].
  lia.
Qed.

Lemma proof_of_cmp_polar_safety_wit_10_split_goal_2 : cmp_polar_safety_wit_10_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold point_in_bound, Point_Order.point_in_bound,
    point_mk, point_bound, Point_Order.point_bound in *; simpl in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  assert (-20000 <= b_x - a_x <= 20000); [lia |].
  assert (-20000 <= gp_x - a_x <= 20000); [lia |].
  assert (-400000000 <=
      (b_x - a_x) * (gp_x - a_x) <= 400000000);
    [destruct (Z_le_gt_dec 0 (b_x - a_x));
     destruct (Z_le_gt_dec 0 (gp_x - a_x)); nia |].
  lia.
Qed.

Lemma proof_of_cmp_polar_safety_wit_10 : cmp_polar_safety_wit_10.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_cmp_polar_safety_wit_10_split_goal_1.
  - Goal_apply proof_of_cmp_polar_safety_wit_10_split_goal_2.
Qed.

Lemma proof_of_cmp_polar_safety_wit_11_split_goal_1 : cmp_polar_safety_wit_11_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold point_in_bound, Point_Order.point_in_bound,
    point_mk, point_bound, Point_Order.point_bound in *; simpl in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  lia.
Qed.

Lemma proof_of_cmp_polar_safety_wit_11_split_goal_2 : cmp_polar_safety_wit_11_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold point_in_bound, Point_Order.point_in_bound,
    point_mk, point_bound, Point_Order.point_bound in *; simpl in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  lia.
Qed.

Lemma proof_of_cmp_polar_safety_wit_11 : cmp_polar_safety_wit_11.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_cmp_polar_safety_wit_11_split_goal_1.
  - Goal_apply proof_of_cmp_polar_safety_wit_11_split_goal_2.
Qed.

Lemma proof_of_cmp_polar_safety_wit_12_split_goal_1 : cmp_polar_safety_wit_12_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold point_in_bound, Point_Order.point_in_bound,
    point_mk, point_bound, Point_Order.point_bound in *; simpl in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  lia.
Qed.

Lemma proof_of_cmp_polar_safety_wit_12_split_goal_2 : cmp_polar_safety_wit_12_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold point_in_bound, Point_Order.point_in_bound,
    point_mk, point_bound, Point_Order.point_bound in *; simpl in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  lia.
Qed.

Lemma proof_of_cmp_polar_safety_wit_12 : cmp_polar_safety_wit_12.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_cmp_polar_safety_wit_12_split_goal_1.
  - Goal_apply proof_of_cmp_polar_safety_wit_12_split_goal_2.
Qed.

Lemma proof_of_cmp_polar_entail_wit_2_split_goal_1 : cmp_polar_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold point_colinear in *.
  rewrite <- point_cross_by_value_point.
  simpl in *.
  nia.
Qed.

Lemma proof_of_cmp_polar_entail_wit_2_split_goal_2 : cmp_polar_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite <- point_cross_by_value_point.
  simpl in *.
  nia.
Qed.

Lemma proof_of_cmp_polar_entail_wit_2 : cmp_polar_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cmp_polar_entail_wit_2_split_goal_1.
  Goal_apply proof_of_cmp_polar_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_cmp_polar_entail_wit_3_split_goal_1 : cmp_polar_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto || reflexivity).
Qed.

Lemma proof_of_cmp_polar_entail_wit_3 : cmp_polar_entail_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cmp_polar_entail_wit_3_split_goal_1.
Qed.

Lemma proof_of_cmp_polar_return_wit_1_split_goal_1 : cmp_polar_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold point_cmp_polar.
  match goal with H : ?cr = point_cross _ _ _ |- _ => rewrite <- H end.
  destruct (Z_gt_dec cr 0); [nia |].
  destruct (Z_lt_dec cr 0); [nia |].
  match goal with H : ?mid = point_at_mid _ _ _ |- _ => rewrite <- H end.
  destruct (Z_gt_dec mid 0); [nia |].
  destruct (Z_lt_dec mid 0); [nia |].
  match goal with
  | H : retval = point_cmp_leftdown _ _ |- _ => rewrite H
  end.
  apply point_cmp_leftdown_eq_cmp_xy.
Qed.

Lemma proof_of_cmp_polar_return_wit_1 : cmp_polar_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cmp_polar_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_cmp_polar_return_wit_2_split_goal_1 : cmp_polar_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold point_cmp_polar.
  match goal with H : ?cr = point_cross _ _ _ |- _ => rewrite <- H end.
  destruct (Z_gt_dec cr 0); [nia |].
  destruct (Z_lt_dec cr 0); [nia |].
  match goal with H : ?mid = point_at_mid _ _ _ |- _ => rewrite <- H end.
  destruct (Z_gt_dec mid 0); [nia |].
  destruct (Z_lt_dec mid 0); [nia |].
  unfold point_cmp_xy, point_mk.
  simpl.
  repeat match goal with
  | |- context [Z_lt_dec ?a ?b] => destruct (Z_lt_dec a b); try nia
  | |- context [Z_gt_dec ?a ?b] => destruct (Z_gt_dec a b); try nia
  end.
Qed.

Lemma proof_of_cmp_polar_return_wit_2 : cmp_polar_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cmp_polar_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_cmp_polar_return_wit_3_split_goal_1 : cmp_polar_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold point_cmp_polar.
  match goal with H : ?cr = point_cross _ _ _ |- _ => rewrite <- H end.
  destruct (Z_gt_dec cr 0); [nia |].
  destruct (Z_lt_dec cr 0); [nia |].
  match goal with H : ?mid = point_at_mid _ _ _ |- _ => rewrite <- H end.
  destruct (Z_gt_dec mid 0); [nia |].
  destruct (Z_lt_dec mid 0); [nia |].
  unfold point_cmp_xy, point_mk.
  simpl.
  repeat match goal with
  | |- context [Z_lt_dec ?a ?b] => destruct (Z_lt_dec a b); try nia
  | |- context [Z_gt_dec ?a ?b] => destruct (Z_gt_dec a b); try nia
  end.
Qed.

Lemma proof_of_cmp_polar_return_wit_3 : cmp_polar_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cmp_polar_return_wit_3_split_goal_1.
Qed.

Lemma proof_of_cmp_polar_return_wit_4_split_goal_1 : cmp_polar_return_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold point_cmp_polar.
  replace (point_cross (point_mk gp_x gp_y)
             (point_mk a_x a_y) (point_mk b_x b_y))
    with retval.
  - destruct (Z_gt_dec retval 0); [nia |].
    destruct (Z_lt_dec retval 0); nia.
  - rewrite <- point_cross_by_value_point.
    simpl.
    nia.
Qed.

Lemma proof_of_cmp_polar_return_wit_4 : cmp_polar_return_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cmp_polar_return_wit_4_split_goal_1.
Qed.

Lemma proof_of_cmp_polar_return_wit_5_split_goal_1 : cmp_polar_return_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold point_cmp_polar.
  replace (point_cross (point_mk gp_x gp_y)
             (point_mk a_x a_y) (point_mk b_x b_y))
    with retval.
  - destruct (Z_gt_dec retval 0); nia.
  - rewrite <- point_cross_by_value_point.
    simpl.
    nia.
Qed.

Lemma proof_of_cmp_polar_return_wit_5 : cmp_polar_return_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cmp_polar_return_wit_5_split_goal_1.
Qed.
