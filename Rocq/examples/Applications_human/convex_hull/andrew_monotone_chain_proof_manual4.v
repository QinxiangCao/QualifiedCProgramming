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

Require Import SimpleC.EE.Applications_human.convex_hull.andrew_monotone_chain_proof_manual3.

Lemma proof_of_andrew_build_from_sorted_partial_solve_wit_7_pure_split_goal_1 : andrew_build_from_sorted_partial_solve_wit_7_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  match goal with
  | |- context [Znth ?idx ?xs ?d] =>
      match goal with
      | Hinv : andrew_lower_scan_inv _ _ _ _ |- _ =>
          unfold andrew_lower_scan_inv in Hinv;
          destruct Hinv as [_ [Hlen [_ [Hbound _]]]]
      end;
      pose proof (points_in_bound_Znth xs idx d Hbound) as Hpt;
      assert (Hidx : 0 <= idx < Zlength xs) by lia;
      specialize (Hpt Hidx);
      unfold point_in_bound, Point_Order.point_in_bound in Hpt;
      unfold point_bound, Point_Order.point_bound;
      destruct Hpt as [[Hxlo Hxhi] [Hylo Hyhi]];
      try exact Hxlo; try exact Hxhi; try exact Hylo; try exact Hyhi
  end.
Qed.

Lemma proof_of_andrew_build_from_sorted_partial_solve_wit_7_pure_split_goal_2 : andrew_build_from_sorted_partial_solve_wit_7_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  match goal with
  | |- context [Znth ?idx ?xs ?d] =>
      match goal with
      | Hinv : andrew_lower_scan_inv _ _ _ _ |- _ =>
          unfold andrew_lower_scan_inv in Hinv;
          destruct Hinv as [_ [Hlen [_ [Hbound _]]]]
      end;
      pose proof (points_in_bound_Znth xs idx d Hbound) as Hpt;
      assert (Hidx : 0 <= idx < Zlength xs) by lia;
      specialize (Hpt Hidx);
      unfold point_in_bound, Point_Order.point_in_bound in Hpt;
      unfold point_bound, Point_Order.point_bound;
      destruct Hpt as [[Hxlo Hxhi] [Hylo Hyhi]];
      try exact Hxlo; try exact Hxhi; try exact Hylo; try exact Hyhi
  end.
Qed.

Lemma proof_of_andrew_build_from_sorted_partial_solve_wit_7_pure_split_goal_3 : andrew_build_from_sorted_partial_solve_wit_7_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  match goal with
  | |- context [Znth ?idx ?xs ?d] =>
      match goal with
      | Hinv : andrew_lower_scan_inv _ _ _ _ |- _ =>
          unfold andrew_lower_scan_inv in Hinv;
          destruct Hinv as [_ [Hlen [_ [Hbound _]]]]
      end;
      pose proof (points_in_bound_Znth xs idx d Hbound) as Hpt;
      assert (Hidx : 0 <= idx < Zlength xs) by lia;
      specialize (Hpt Hidx);
      unfold point_in_bound, Point_Order.point_in_bound in Hpt;
      unfold point_bound, Point_Order.point_bound;
      destruct Hpt as [[Hxlo Hxhi] [Hylo Hyhi]];
      try exact Hxlo; try exact Hxhi; try exact Hylo; try exact Hyhi
  end.
Qed.

Lemma proof_of_andrew_build_from_sorted_partial_solve_wit_7_pure_split_goal_4 : andrew_build_from_sorted_partial_solve_wit_7_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  match goal with
  | |- context [Znth ?idx ?xs ?d] =>
      match goal with
      | Hinv : andrew_lower_scan_inv _ _ _ _ |- _ =>
          unfold andrew_lower_scan_inv in Hinv;
          destruct Hinv as [_ [Hlen [_ [Hbound _]]]]
      end;
      pose proof (points_in_bound_Znth xs idx d Hbound) as Hpt;
      assert (Hidx : 0 <= idx < Zlength xs) by lia;
      specialize (Hpt Hidx);
      unfold point_in_bound, Point_Order.point_in_bound in Hpt;
      unfold point_bound, Point_Order.point_bound;
      destruct Hpt as [[Hxlo Hxhi] [Hylo Hyhi]];
      try exact Hxlo; try exact Hxhi; try exact Hylo; try exact Hyhi
  end.
Qed.

Lemma proof_of_andrew_build_from_sorted_partial_solve_wit_7_pure_split_goal_5 : andrew_build_from_sorted_partial_solve_wit_7_pure_split_goal_5.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  match goal with
  | |- context [Znth ?idx ?xs ?d] =>
      match goal with
      | Hinv : andrew_lower_scan_inv _ _ _ _ |- _ =>
          unfold andrew_lower_scan_inv in Hinv;
          destruct Hinv as [_ [Hlen [_ [Hbound _]]]]
      end;
      pose proof (points_in_bound_Znth xs idx d Hbound) as Hpt;
      assert (Hidx : 0 <= idx < Zlength xs) by lia;
      specialize (Hpt Hidx);
      unfold point_in_bound, Point_Order.point_in_bound in Hpt;
      unfold point_bound, Point_Order.point_bound;
      destruct Hpt as [[Hxlo Hxhi] [Hylo Hyhi]];
      try exact Hxlo; try exact Hxhi; try exact Hylo; try exact Hyhi
  end.
Qed.

Lemma proof_of_andrew_build_from_sorted_partial_solve_wit_7_pure_split_goal_6 : andrew_build_from_sorted_partial_solve_wit_7_pure_split_goal_6.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  match goal with
  | |- context [Znth ?idx ?xs ?d] =>
      match goal with
      | Hinv : andrew_lower_scan_inv _ _ _ _ |- _ =>
          unfold andrew_lower_scan_inv in Hinv;
          destruct Hinv as [_ [Hlen [_ [Hbound _]]]]
      end;
      pose proof (points_in_bound_Znth xs idx d Hbound) as Hpt;
      assert (Hidx : 0 <= idx < Zlength xs) by lia;
      specialize (Hpt Hidx);
      unfold point_in_bound, Point_Order.point_in_bound in Hpt;
      unfold point_bound, Point_Order.point_bound;
      destruct Hpt as [[Hxlo Hxhi] [Hylo Hyhi]];
      try exact Hxlo; try exact Hxhi; try exact Hylo; try exact Hyhi
  end.
Qed.

Lemma proof_of_andrew_build_from_sorted_partial_solve_wit_7_pure_split_goal_7 : andrew_build_from_sorted_partial_solve_wit_7_pure_split_goal_7.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  match goal with
  | |- context [Znth ?idx ?xs ?d] =>
      match goal with
      | Hinv : andrew_lower_scan_inv _ _ _ _ |- _ =>
          unfold andrew_lower_scan_inv in Hinv;
          destruct Hinv as [_ [Hlen [_ [Hbound _]]]]
      end;
      pose proof (points_in_bound_Znth xs idx d Hbound) as Hpt;
      assert (Hidx : 0 <= idx < Zlength xs) by lia;
      specialize (Hpt Hidx);
      unfold point_in_bound, Point_Order.point_in_bound in Hpt;
      unfold point_bound, Point_Order.point_bound;
      destruct Hpt as [[Hxlo Hxhi] [Hylo Hyhi]];
      try exact Hxlo; try exact Hxhi; try exact Hylo; try exact Hyhi
  end.
Qed.

Lemma proof_of_andrew_build_from_sorted_partial_solve_wit_7_pure_split_goal_8 : andrew_build_from_sorted_partial_solve_wit_7_pure_split_goal_8.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  match goal with
  | |- context [Znth ?idx ?xs ?d] =>
      match goal with
      | Hinv : andrew_lower_scan_inv _ _ _ _ |- _ =>
          unfold andrew_lower_scan_inv in Hinv;
          destruct Hinv as [_ [Hlen [_ [Hbound _]]]]
      end;
      pose proof (points_in_bound_Znth xs idx d Hbound) as Hpt;
      assert (Hidx : 0 <= idx < Zlength xs) by lia;
      specialize (Hpt Hidx);
      unfold point_in_bound, Point_Order.point_in_bound in Hpt;
      unfold point_bound, Point_Order.point_bound;
      destruct Hpt as [[Hxlo Hxhi] [Hylo Hyhi]];
      try exact Hxlo; try exact Hxhi; try exact Hylo; try exact Hyhi
  end.
Qed.

Lemma proof_of_andrew_build_from_sorted_partial_solve_wit_7_pure_split_goal_9 : andrew_build_from_sorted_partial_solve_wit_7_pure_split_goal_9.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  match goal with
  | Hpt : point_in_bound _ |- _ =>
      unfold point_in_bound, Point_Order.point_in_bound in Hpt;
      unfold point_bound, Point_Order.point_bound in Hpt;
      destruct Hpt as [[Hxlo Hxhi] [Hylo Hyhi]]
  end.
  unfold point_bound, Point_Order.point_bound.
  try exact Hxlo; try exact Hxhi; try exact Hylo; try exact Hyhi.
Qed.

Lemma proof_of_andrew_build_from_sorted_partial_solve_wit_7_pure_split_goal_10 : andrew_build_from_sorted_partial_solve_wit_7_pure_split_goal_10.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  match goal with
  | Hpt : point_in_bound _ |- _ =>
      unfold point_in_bound, Point_Order.point_in_bound in Hpt;
      unfold point_bound, Point_Order.point_bound in Hpt;
      destruct Hpt as [[Hxlo Hxhi] [Hylo Hyhi]]
  end.
  unfold point_bound, Point_Order.point_bound.
  try exact Hxlo; try exact Hxhi; try exact Hylo; try exact Hyhi.
Qed.

Lemma proof_of_andrew_build_from_sorted_partial_solve_wit_7_pure_split_goal_11 : andrew_build_from_sorted_partial_solve_wit_7_pure_split_goal_11.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  match goal with
  | Hpt : point_in_bound _ |- _ =>
      unfold point_in_bound, Point_Order.point_in_bound in Hpt;
      unfold point_bound, Point_Order.point_bound in Hpt;
      destruct Hpt as [[Hxlo Hxhi] [Hylo Hyhi]]
  end.
  unfold point_bound, Point_Order.point_bound.
  try exact Hxlo; try exact Hxhi; try exact Hylo; try exact Hyhi.
Qed.

Lemma proof_of_andrew_build_from_sorted_partial_solve_wit_7_pure_split_goal_12 : andrew_build_from_sorted_partial_solve_wit_7_pure_split_goal_12.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  match goal with
  | Hpt : point_in_bound _ |- _ =>
      unfold point_in_bound, Point_Order.point_in_bound in Hpt;
      unfold point_bound, Point_Order.point_bound in Hpt;
      destruct Hpt as [[Hxlo Hxhi] [Hylo Hyhi]]
  end.
  unfold point_bound, Point_Order.point_bound.
  try exact Hxlo; try exact Hxhi; try exact Hylo; try exact Hyhi.
Qed.

Lemma proof_of_andrew_build_from_sorted_partial_solve_wit_7_pure : andrew_build_from_sorted_partial_solve_wit_7_pure.
Proof.
  aggressive_pre_process.
  + Goal_apply proof_of_andrew_build_from_sorted_partial_solve_wit_7_pure_split_goal_1.
  + Goal_apply proof_of_andrew_build_from_sorted_partial_solve_wit_7_pure_split_goal_2.
  + Goal_apply proof_of_andrew_build_from_sorted_partial_solve_wit_7_pure_split_goal_3.
  + Goal_apply proof_of_andrew_build_from_sorted_partial_solve_wit_7_pure_split_goal_4.
  + Goal_apply proof_of_andrew_build_from_sorted_partial_solve_wit_7_pure_split_goal_5.
  + Goal_apply proof_of_andrew_build_from_sorted_partial_solve_wit_7_pure_split_goal_6.
  + Goal_apply proof_of_andrew_build_from_sorted_partial_solve_wit_7_pure_split_goal_7.
  + Goal_apply proof_of_andrew_build_from_sorted_partial_solve_wit_7_pure_split_goal_8.
  + Goal_apply proof_of_andrew_build_from_sorted_partial_solve_wit_7_pure_split_goal_9.
  + Goal_apply proof_of_andrew_build_from_sorted_partial_solve_wit_7_pure_split_goal_10.
  + Goal_apply proof_of_andrew_build_from_sorted_partial_solve_wit_7_pure_split_goal_11.
  + Goal_apply proof_of_andrew_build_from_sorted_partial_solve_wit_7_pure_split_goal_12.
Qed.

Lemma proof_of_andrew_build_from_sorted_partial_solve_wit_20_pure_split_goal_1 : andrew_build_from_sorted_partial_solve_wit_20_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  match goal with
  | |- context [Znth ?idx ?xs ?d] =>
      unfold andrew_upper_scan_inv in PreH23;
      destruct PreH23 as [_ [_ [Hlen [_ [Hbound _]]]]];
      pose proof (points_in_bound_Znth xs idx d Hbound) as Hpt;
      assert (Hidx : 0 <= idx < Zlength hull_cur) by lia;
      specialize (Hpt Hidx);
      unfold point_in_bound, Point_Order.point_in_bound in Hpt;
      unfold point_bound, Point_Order.point_bound;
      destruct Hpt as [[Hxlo Hxhi] [Hylo Hyhi]];
      try exact Hxlo; try exact Hxhi; try exact Hylo; try exact Hyhi
  end.
Qed.

Lemma proof_of_andrew_build_from_sorted_partial_solve_wit_20_pure_split_goal_2 : andrew_build_from_sorted_partial_solve_wit_20_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  match goal with
  | |- context [Znth ?idx ?xs ?d] =>
      unfold andrew_upper_scan_inv in PreH23;
      destruct PreH23 as [_ [_ [Hlen [_ [Hbound _]]]]];
      pose proof (points_in_bound_Znth xs idx d Hbound) as Hpt;
      assert (Hidx : 0 <= idx < Zlength hull_cur) by lia;
      specialize (Hpt Hidx);
      unfold point_in_bound, Point_Order.point_in_bound in Hpt;
      unfold point_bound, Point_Order.point_bound;
      destruct Hpt as [[Hxlo Hxhi] [Hylo Hyhi]];
      try exact Hxlo; try exact Hxhi; try exact Hylo; try exact Hyhi
  end.
Qed.

Lemma proof_of_andrew_build_from_sorted_partial_solve_wit_20_pure_split_goal_3 : andrew_build_from_sorted_partial_solve_wit_20_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  match goal with
  | |- context [Znth ?idx ?xs ?d] =>
      unfold andrew_upper_scan_inv in PreH23;
      destruct PreH23 as [_ [_ [Hlen [_ [Hbound _]]]]];
      pose proof (points_in_bound_Znth xs idx d Hbound) as Hpt;
      assert (Hidx : 0 <= idx < Zlength hull_cur) by lia;
      specialize (Hpt Hidx);
      unfold point_in_bound, Point_Order.point_in_bound in Hpt;
      unfold point_bound, Point_Order.point_bound;
      destruct Hpt as [[Hxlo Hxhi] [Hylo Hyhi]];
      try exact Hxlo; try exact Hxhi; try exact Hylo; try exact Hyhi
  end.
Qed.

Lemma proof_of_andrew_build_from_sorted_partial_solve_wit_20_pure_split_goal_4 : andrew_build_from_sorted_partial_solve_wit_20_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  match goal with
  | |- context [Znth ?idx ?xs ?d] =>
      unfold andrew_upper_scan_inv in PreH23;
      destruct PreH23 as [_ [_ [Hlen [_ [Hbound _]]]]];
      pose proof (points_in_bound_Znth xs idx d Hbound) as Hpt;
      assert (Hidx : 0 <= idx < Zlength hull_cur) by lia;
      specialize (Hpt Hidx);
      unfold point_in_bound, Point_Order.point_in_bound in Hpt;
      unfold point_bound, Point_Order.point_bound;
      destruct Hpt as [[Hxlo Hxhi] [Hylo Hyhi]];
      try exact Hxlo; try exact Hxhi; try exact Hylo; try exact Hyhi
  end.
Qed.

Lemma proof_of_andrew_build_from_sorted_partial_solve_wit_20_pure_split_goal_5 : andrew_build_from_sorted_partial_solve_wit_20_pure_split_goal_5.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  match goal with
  | |- context [Znth ?idx ?xs ?d] =>
      unfold andrew_upper_scan_inv in PreH23;
      destruct PreH23 as [_ [_ [Hlen [_ [Hbound _]]]]];
      pose proof (points_in_bound_Znth xs idx d Hbound) as Hpt;
      assert (Hidx : 0 <= idx < Zlength hull_cur) by lia;
      specialize (Hpt Hidx);
      unfold point_in_bound, Point_Order.point_in_bound in Hpt;
      unfold point_bound, Point_Order.point_bound;
      destruct Hpt as [[Hxlo Hxhi] [Hylo Hyhi]];
      try exact Hxlo; try exact Hxhi; try exact Hylo; try exact Hyhi
  end.
Qed.

Lemma proof_of_andrew_build_from_sorted_partial_solve_wit_20_pure_split_goal_6 : andrew_build_from_sorted_partial_solve_wit_20_pure_split_goal_6.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  match goal with
  | |- context [Znth ?idx ?xs ?d] =>
      unfold andrew_upper_scan_inv in PreH23;
      destruct PreH23 as [_ [_ [Hlen [_ [Hbound _]]]]];
      pose proof (points_in_bound_Znth xs idx d Hbound) as Hpt;
      assert (Hidx : 0 <= idx < Zlength hull_cur) by lia;
      specialize (Hpt Hidx);
      unfold point_in_bound, Point_Order.point_in_bound in Hpt;
      unfold point_bound, Point_Order.point_bound;
      destruct Hpt as [[Hxlo Hxhi] [Hylo Hyhi]];
      try exact Hxlo; try exact Hxhi; try exact Hylo; try exact Hyhi
  end.
Qed.

Lemma proof_of_andrew_build_from_sorted_partial_solve_wit_20_pure_split_goal_7 : andrew_build_from_sorted_partial_solve_wit_20_pure_split_goal_7.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  match goal with
  | |- context [Znth ?idx ?xs ?d] =>
      unfold andrew_upper_scan_inv in PreH23;
      destruct PreH23 as [_ [_ [Hlen [_ [Hbound _]]]]];
      pose proof (points_in_bound_Znth xs idx d Hbound) as Hpt;
      assert (Hidx : 0 <= idx < Zlength hull_cur) by lia;
      specialize (Hpt Hidx);
      unfold point_in_bound, Point_Order.point_in_bound in Hpt;
      unfold point_bound, Point_Order.point_bound;
      destruct Hpt as [[Hxlo Hxhi] [Hylo Hyhi]];
      try exact Hxlo; try exact Hxhi; try exact Hylo; try exact Hyhi
  end.
Qed.

Lemma proof_of_andrew_build_from_sorted_partial_solve_wit_20_pure_split_goal_8 : andrew_build_from_sorted_partial_solve_wit_20_pure_split_goal_8.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  match goal with
  | |- context [Znth ?idx ?xs ?d] =>
      unfold andrew_upper_scan_inv in PreH23;
      destruct PreH23 as [_ [_ [Hlen [_ [Hbound _]]]]];
      pose proof (points_in_bound_Znth xs idx d Hbound) as Hpt;
      assert (Hidx : 0 <= idx < Zlength hull_cur) by lia;
      specialize (Hpt Hidx);
      unfold point_in_bound, Point_Order.point_in_bound in Hpt;
      unfold point_bound, Point_Order.point_bound;
      destruct Hpt as [[Hxlo Hxhi] [Hylo Hyhi]];
      try exact Hxlo; try exact Hxhi; try exact Hylo; try exact Hyhi
  end.
Qed.

Lemma proof_of_andrew_build_from_sorted_partial_solve_wit_20_pure_split_goal_9 : andrew_build_from_sorted_partial_solve_wit_20_pure_split_goal_9.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold point_in_bound, Point_Order.point_in_bound in PreH22.
  unfold point_bound, Point_Order.point_bound.
  destruct PreH22 as [[Hxlo Hxhi] [Hylo Hyhi]].
  try exact Hxlo; try exact Hxhi; try exact Hylo; try exact Hyhi.
Qed.

Lemma proof_of_andrew_build_from_sorted_partial_solve_wit_20_pure_split_goal_10 : andrew_build_from_sorted_partial_solve_wit_20_pure_split_goal_10.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold point_in_bound, Point_Order.point_in_bound in PreH22.
  unfold point_bound, Point_Order.point_bound.
  destruct PreH22 as [[Hxlo Hxhi] [Hylo Hyhi]].
  try exact Hxlo; try exact Hxhi; try exact Hylo; try exact Hyhi.
Qed.

Lemma proof_of_andrew_build_from_sorted_partial_solve_wit_20_pure_split_goal_11 : andrew_build_from_sorted_partial_solve_wit_20_pure_split_goal_11.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold point_in_bound, Point_Order.point_in_bound in PreH22.
  unfold point_bound, Point_Order.point_bound.
  destruct PreH22 as [[Hxlo Hxhi] [Hylo Hyhi]].
  try exact Hxlo; try exact Hxhi; try exact Hylo; try exact Hyhi.
Qed.

Lemma proof_of_andrew_build_from_sorted_partial_solve_wit_20_pure_split_goal_12 : andrew_build_from_sorted_partial_solve_wit_20_pure_split_goal_12.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold point_in_bound, Point_Order.point_in_bound in PreH22.
  unfold point_bound, Point_Order.point_bound.
  destruct PreH22 as [[Hxlo Hxhi] [Hylo Hyhi]].
  try exact Hxlo; try exact Hxhi; try exact Hylo; try exact Hyhi.
Qed.

Lemma proof_of_andrew_build_from_sorted_partial_solve_wit_20_pure : andrew_build_from_sorted_partial_solve_wit_20_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_andrew_build_from_sorted_partial_solve_wit_20_pure_split_goal_1.
  - Goal_apply proof_of_andrew_build_from_sorted_partial_solve_wit_20_pure_split_goal_2.
  - Goal_apply proof_of_andrew_build_from_sorted_partial_solve_wit_20_pure_split_goal_3.
  - Goal_apply proof_of_andrew_build_from_sorted_partial_solve_wit_20_pure_split_goal_4.
  - Goal_apply proof_of_andrew_build_from_sorted_partial_solve_wit_20_pure_split_goal_5.
  - Goal_apply proof_of_andrew_build_from_sorted_partial_solve_wit_20_pure_split_goal_6.
  - Goal_apply proof_of_andrew_build_from_sorted_partial_solve_wit_20_pure_split_goal_7.
  - Goal_apply proof_of_andrew_build_from_sorted_partial_solve_wit_20_pure_split_goal_8.
  - Goal_apply proof_of_andrew_build_from_sorted_partial_solve_wit_20_pure_split_goal_9.
  - Goal_apply proof_of_andrew_build_from_sorted_partial_solve_wit_20_pure_split_goal_10.
  - Goal_apply proof_of_andrew_build_from_sorted_partial_solve_wit_20_pure_split_goal_11.
  - Goal_apply proof_of_andrew_build_from_sorted_partial_solve_wit_20_pure_split_goal_12.
Qed.

Lemma proof_of_andrew_monotone_chain_entail_wit_1_split_goal_1 : andrew_monotone_chain_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto). unfold point_xy_sorted. rewrite PreH1. exact PreH5.
Qed.

Lemma proof_of_andrew_monotone_chain_entail_wit_1_split_goal_2 : andrew_monotone_chain_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  eapply points_not_all_same_permutation_worker; eauto.
Qed.

Lemma proof_of_andrew_monotone_chain_entail_wit_1 : andrew_monotone_chain_entail_wit_1.
Proof.
  aggressive_pre_process.
  + Goal_apply proof_of_andrew_monotone_chain_entail_wit_1_split_goal_1.
  + Goal_apply proof_of_andrew_monotone_chain_entail_wit_1_split_goal_2.
Qed.

Lemma proof_of_andrew_monotone_chain_return_wit_1_split_goal_1 : andrew_monotone_chain_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  eapply is_convex_hull_base_permutation; eauto.
Qed.

Lemma proof_of_andrew_monotone_chain_return_wit_1_split_goal_2 : andrew_monotone_chain_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  eapply Permutation_trans; eauto.
Qed.

Lemma proof_of_andrew_monotone_chain_return_wit_1 : andrew_monotone_chain_return_wit_1.
Proof.
  aggressive_pre_process.
  + Goal_apply proof_of_andrew_monotone_chain_return_wit_1_split_goal_1.
  + Goal_apply proof_of_andrew_monotone_chain_return_wit_1_split_goal_2.
Qed.

Lemma proof_of_andrew_build_from_sorted_low_level_spec_entail_high_level_spec : andrew_build_from_sorted_low_level_spec_entail_high_level_spec.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists pts_l.
  Exists (result_state (equiv empty_point_stack)
    (andrew_monotone_chain_m pts_l)).
  split_pure_spatial.
  - cancel (PointArray.full pts n pts_l).
    cancel (PointArray.undef_full hull (2 * n)).
    Intros_r retval.
    apply derivable1_wand_sepcon_adjoint.
    LLM_pre_process ltac:(int_auto).
    Intros pts_out_2.
    Intros hull_out_2.
    Intros.
    LLM_pre_process ltac:(int_auto).
    Exists pts_out_2.
    Exists hull_out_2.
    split_pure_spatial.
    + LLM_pre_process ltac:(int_auto).
    + split_pures.
      * dump_pre_spatial. assumption.
      * dump_pre_spatial. assumption.
      * dump_pre_spatial. assumption.
      * dump_pre_spatial. assumption.
	      * dump_pre_spatial. assumption.
	      * dump_pre_spatial. assumption.
	      * dump_pre_spatial. assumption.
	      * dump_pre_spatial.
	        match goal with Hsafe : safeExec _ (return tt) _ |- _ => rename Hsafe into Hexec end.
            change (result_state (equiv empty_point_stack)
	          (andrew_monotone_chain_m pts_l))
	          with (fun _ : unit => result_state (equiv empty_point_stack)
	            (andrew_monotone_chain_m pts_l) tt) in Hexec.
	        destruct (safeExec_ret_tt _ _ Hexec) as [s [Heq Hres]].
        change (rev hull_out_2 = s) in Heq.
        subst s.
        pose proof (Hoare_result_state
          (fun _ : list Point =>
            Andrew_Monotone_Chain.point_xy_sorted pts_l /\
            Andrew_Monotone_Chain.point_list_non_singleton pts_l)
          (andrew_monotone_chain_m pts_l)
          (fun (_ : unit) (T : list Point) =>
            T = Andrew_Monotone_Chain.andrew_hull pts_l /\
            Maximality.is_convex_hull pts_l T)
          (Andrew_Monotone_Chain_M.andrew_monotone_chain_correct pts_l)) as Hrs.
        specialize (Hrs tt (rev hull_out_2)) as Hrs.
        unfold is_convex_hull.
        right.
        apply Hrs.
        destruct Hres as [s0 [Hs0 Hc]].
        exists s0. split.
        -- split.
           ++ apply public_point_xy_sorted_to_andrew_worker. assumption.
           ++ apply points_not_all_same_non_singleton_worker. assumption.
        -- exact Hc.
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      apply safeExec_result_state.
      exists empty_point_stack.
      unfold equiv.
      reflexivity.
Qed.
