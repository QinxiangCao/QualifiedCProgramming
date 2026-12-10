From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P071_2044H_hard_demon_problem_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P071_2044H_hard_demon_problem_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_lib.
Local Open Scope sac.

Lemma proof_of_rect_safety_wit_1_split_goal_1 : rect_safety_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H : RectanglesBounded _ _ _ |- _ =>
      specialize (H x1 y1 x2 y2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia));
      unfold RectLookup in H
  end.

  lia.
Qed.

Lemma proof_of_rect_safety_wit_1_split_goal_2 : rect_safety_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H : RectanglesBounded _ _ _ |- _ =>
      specialize (H x1 y1 x2 y2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia));
      unfold RectLookup in H
  end.

  lia.
Qed.

Lemma proof_of_rect_safety_wit_1 : rect_safety_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_rect_safety_wit_1_split_goal_1.
  - Goal_apply proof_of_rect_safety_wit_1_split_goal_2.
Qed.

Lemma proof_of_rect_safety_wit_6_split_goal_1 : rect_safety_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H : RectIntermediatesSafe _ _ |- _ =>
      specialize (H x1 y1 x2 y2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia));
      cbn zeta in H
  end.

  lia.
Qed.

Lemma proof_of_rect_safety_wit_6_split_goal_2 : rect_safety_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H : RectIntermediatesSafe _ _ |- _ =>
      specialize (H x1 y1 x2 y2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia));
      cbn zeta in H
  end.

  lia.
Qed.

Lemma proof_of_rect_safety_wit_6 : rect_safety_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_rect_safety_wit_6_split_goal_1.
  - Goal_apply proof_of_rect_safety_wit_6_split_goal_2.
Qed.

Lemma proof_of_rect_safety_wit_10_split_goal_1 : rect_safety_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H : RectIntermediatesSafe _ _ |- _ =>
      specialize (H x1 y1 x2 y2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia));
      cbn zeta in H
  end.

  lia.
Qed.

Lemma proof_of_rect_safety_wit_10_split_goal_2 : rect_safety_wit_10_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H : RectIntermediatesSafe _ _ |- _ =>
      specialize (H x1 y1 x2 y2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia));
      cbn zeta in H
  end.

  lia.
Qed.

Lemma proof_of_rect_safety_wit_10 : rect_safety_wit_10.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_rect_safety_wit_10_split_goal_1.
  - Goal_apply proof_of_rect_safety_wit_10_split_goal_2.
Qed.

Lemma proof_of_rect_entail_wit_1_split_goal_1 : rect_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  nia.
Qed.

Lemma proof_of_rect_entail_wit_1_split_goal_2 : rect_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  nia.
Qed.

Lemma proof_of_rect_entail_wit_1_split_goal_3 : rect_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  nia.
Qed.

Lemma proof_of_rect_entail_wit_1_split_goal_4 : rect_entail_wit_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  nia.
Qed.

Lemma proof_of_rect_entail_wit_1 : rect_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_rect_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_rect_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_rect_entail_wit_1_split_goal_3.
  - Goal_apply proof_of_rect_entail_wit_1_split_goal_4.
Qed.

Lemma proof_of_rect_return_wit_1_split_goal_1 : rect_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : RectanglesBounded _ _ _ |- _ =>
      specialize (H x1 y1 x2 y2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia));
      unfold RectLookup in H
  end.
  lia.
Qed.

Lemma proof_of_rect_return_wit_1_split_goal_2 : rect_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : RectanglesBounded _ _ _ |- _ =>
      specialize (H x1 y1 x2 y2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia));
      unfold RectLookup in H
  end.
  lia.
Qed.

Lemma proof_of_rect_return_wit_1_split_goal_3 : rect_return_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).

Qed.

Lemma proof_of_rect_return_wit_1 : rect_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_rect_return_wit_1_split_goal_1.
  - Goal_apply proof_of_rect_return_wit_1_split_goal_2.
  - Goal_apply proof_of_rect_return_wit_1_split_goal_3.
Qed.

Lemma proof_of_solver_safety_wit_11_split_goal_1 : solver_safety_wit_11_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H : PrefixTables matrix_data sum_l row_l col_l n S (i * S + j) |- _ =>
      destruct H as [_ [_ [_ [_ Hlookup]]]]
  end.
  pose proof (Hlookup (i - 1) j ltac:(lia) ltac:(lia) ltac:(nia)) as [Hup _].
  pose proof (Hlookup i (j - 1) ltac:(lia) ltac:(lia) ltac:(nia)) as [Hleft _].
  pose proof (Hlookup (i - 1) (j - 1) ltac:(lia) ltac:(lia) ltac:(nia)) as [Hdiag _].
  assert (Hmat : MatrixValuesBounded matrix_data n) by assumption.
  pose proof (prefix_sum_value_bounds__prefix_sum_safety matrix_data n
    (i - 1) j Hmat ltac:(lia) ltac:(lia) ltac:(lia)) as Bup.
  pose proof (prefix_sum_value_bounds__prefix_sum_safety matrix_data n
    i (j - 1) Hmat ltac:(lia) ltac:(lia) ltac:(lia)) as Bleft.
  pose proof (prefix_sum_value_bounds__prefix_sum_safety matrix_data n
    (i - 1) (j - 1) Hmat ltac:(lia) ltac:(lia) ltac:(lia)) as Bdiag.
  pose proof (Hmat ((i - 1) * n + j - 1) ltac:(nia)) as Bcell.
  replace (i * S + j - S) with ((i - 1) * S + j) by ring.
  try replace (i * S + j - 1) with (i * S + (j - 1)) by ring.
  try replace ((i - 1) * S + j - 1) with ((i - 1) * S + (j - 1)) by ring.
  rewrite Hup.
  try rewrite Hleft.
  try rewrite Hdiag.

  lia.
Qed.

Lemma proof_of_solver_safety_wit_11_split_goal_2 : solver_safety_wit_11_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H : PrefixTables matrix_data sum_l row_l col_l n S (i * S + j) |- _ =>
      destruct H as [_ [_ [_ [_ Hlookup]]]]
  end.
  pose proof (Hlookup (i - 1) j ltac:(lia) ltac:(lia) ltac:(nia)) as [Hup _].
  pose proof (Hlookup i (j - 1) ltac:(lia) ltac:(lia) ltac:(nia)) as [Hleft _].
  pose proof (Hlookup (i - 1) (j - 1) ltac:(lia) ltac:(lia) ltac:(nia)) as [Hdiag _].
  assert (Hmat : MatrixValuesBounded matrix_data n) by assumption.
  pose proof (prefix_sum_value_bounds__prefix_sum_safety matrix_data n
    (i - 1) j Hmat ltac:(lia) ltac:(lia) ltac:(lia)) as Bup.
  pose proof (prefix_sum_value_bounds__prefix_sum_safety matrix_data n
    i (j - 1) Hmat ltac:(lia) ltac:(lia) ltac:(lia)) as Bleft.
  pose proof (prefix_sum_value_bounds__prefix_sum_safety matrix_data n
    (i - 1) (j - 1) Hmat ltac:(lia) ltac:(lia) ltac:(lia)) as Bdiag.
  pose proof (Hmat ((i - 1) * n + j - 1) ltac:(nia)) as Bcell.
  replace (i * S + j - S) with ((i - 1) * S + j) by ring.
  try replace (i * S + j - 1) with (i * S + (j - 1)) by ring.
  try replace ((i - 1) * S + j - 1) with ((i - 1) * S + (j - 1)) by ring.
  rewrite Hup.
  try rewrite Hleft.
  try rewrite Hdiag.

  lia.
Qed.

Lemma proof_of_solver_safety_wit_11 : solver_safety_wit_11.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_11_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_11_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_12_split_goal_1 : solver_safety_wit_12_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H : PrefixTables matrix_data sum_l row_l col_l n S (i * S + j) |- _ =>
      destruct H as [_ [_ [_ [_ Hlookup]]]]
  end.
  pose proof (Hlookup (i - 1) j ltac:(lia) ltac:(lia) ltac:(nia)) as [Hup _].
  pose proof (Hlookup i (j - 1) ltac:(lia) ltac:(lia) ltac:(nia)) as [Hleft _].
  pose proof (Hlookup (i - 1) (j - 1) ltac:(lia) ltac:(lia) ltac:(nia)) as [Hdiag _].
  assert (Hmat : MatrixValuesBounded matrix_data n) by assumption.
  pose proof (prefix_sum_value_bounds__prefix_sum_safety matrix_data n
    (i - 1) j Hmat ltac:(lia) ltac:(lia) ltac:(lia)) as Bup.
  pose proof (prefix_sum_value_bounds__prefix_sum_safety matrix_data n
    i (j - 1) Hmat ltac:(lia) ltac:(lia) ltac:(lia)) as Bleft.
  pose proof (prefix_sum_value_bounds__prefix_sum_safety matrix_data n
    (i - 1) (j - 1) Hmat ltac:(lia) ltac:(lia) ltac:(lia)) as Bdiag.
  pose proof (Hmat ((i - 1) * n + j - 1) ltac:(nia)) as Bcell.
  replace (i * S + j - S) with ((i - 1) * S + j) by ring.
  try replace (i * S + j - 1) with (i * S + (j - 1)) by ring.
  try replace ((i - 1) * S + j - 1) with ((i - 1) * S + (j - 1)) by ring.
  rewrite Hup.
  try rewrite Hleft.
  try rewrite Hdiag.

  lia.
Qed.

Lemma proof_of_solver_safety_wit_12_split_goal_2 : solver_safety_wit_12_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H : PrefixTables matrix_data sum_l row_l col_l n S (i * S + j) |- _ =>
      destruct H as [_ [_ [_ [_ Hlookup]]]]
  end.
  pose proof (Hlookup (i - 1) j ltac:(lia) ltac:(lia) ltac:(nia)) as [Hup _].
  pose proof (Hlookup i (j - 1) ltac:(lia) ltac:(lia) ltac:(nia)) as [Hleft _].
  pose proof (Hlookup (i - 1) (j - 1) ltac:(lia) ltac:(lia) ltac:(nia)) as [Hdiag _].
  assert (Hmat : MatrixValuesBounded matrix_data n) by assumption.
  pose proof (prefix_sum_value_bounds__prefix_sum_safety matrix_data n
    (i - 1) j Hmat ltac:(lia) ltac:(lia) ltac:(lia)) as Bup.
  pose proof (prefix_sum_value_bounds__prefix_sum_safety matrix_data n
    i (j - 1) Hmat ltac:(lia) ltac:(lia) ltac:(lia)) as Bleft.
  pose proof (prefix_sum_value_bounds__prefix_sum_safety matrix_data n
    (i - 1) (j - 1) Hmat ltac:(lia) ltac:(lia) ltac:(lia)) as Bdiag.
  pose proof (Hmat ((i - 1) * n + j - 1) ltac:(nia)) as Bcell.
  replace (i * S + j - S) with ((i - 1) * S + j) by ring.
  try replace (i * S + j - 1) with (i * S + (j - 1)) by ring.
  try replace ((i - 1) * S + j - 1) with ((i - 1) * S + (j - 1)) by ring.
  rewrite Hup.
  try rewrite Hleft.
  try rewrite Hdiag.

  lia.
Qed.

Lemma proof_of_solver_safety_wit_12 : solver_safety_wit_12.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_12_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_12_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_13_split_goal_1 : solver_safety_wit_13_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H : PrefixTables matrix_data sum_l row_l col_l n S (i * S + j) |- _ =>
      destruct H as [_ [_ [_ [_ Hlookup]]]]
  end.
  pose proof (Hlookup (i - 1) j ltac:(lia) ltac:(lia) ltac:(nia)) as [Hup _].
  pose proof (Hlookup i (j - 1) ltac:(lia) ltac:(lia) ltac:(nia)) as [Hleft _].
  pose proof (Hlookup (i - 1) (j - 1) ltac:(lia) ltac:(lia) ltac:(nia)) as [Hdiag _].
  assert (Hmat : MatrixValuesBounded matrix_data n) by assumption.
  pose proof (prefix_sum_value_bounds__prefix_sum_safety matrix_data n
    (i - 1) j Hmat ltac:(lia) ltac:(lia) ltac:(lia)) as Bup.
  pose proof (prefix_sum_value_bounds__prefix_sum_safety matrix_data n
    i (j - 1) Hmat ltac:(lia) ltac:(lia) ltac:(lia)) as Bleft.
  pose proof (prefix_sum_value_bounds__prefix_sum_safety matrix_data n
    (i - 1) (j - 1) Hmat ltac:(lia) ltac:(lia) ltac:(lia)) as Bdiag.
  pose proof (Hmat ((i - 1) * n + j - 1) ltac:(nia)) as Bcell.
  replace (i * S + j - S) with ((i - 1) * S + j) by ring.
  try replace (i * S + j - 1) with (i * S + (j - 1)) by ring.
  try replace ((i - 1) * S + j - 1) with ((i - 1) * S + (j - 1)) by ring.
  rewrite Hup.
  try rewrite Hleft.
  try rewrite Hdiag.

  lia.
Qed.

Lemma proof_of_solver_safety_wit_13_split_goal_2 : solver_safety_wit_13_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H : PrefixTables matrix_data sum_l row_l col_l n S (i * S + j) |- _ =>
      destruct H as [_ [_ [_ [_ Hlookup]]]]
  end.
  pose proof (Hlookup (i - 1) j ltac:(lia) ltac:(lia) ltac:(nia)) as [Hup _].
  pose proof (Hlookup i (j - 1) ltac:(lia) ltac:(lia) ltac:(nia)) as [Hleft _].
  pose proof (Hlookup (i - 1) (j - 1) ltac:(lia) ltac:(lia) ltac:(nia)) as [Hdiag _].
  assert (Hmat : MatrixValuesBounded matrix_data n) by assumption.
  pose proof (prefix_sum_value_bounds__prefix_sum_safety matrix_data n
    (i - 1) j Hmat ltac:(lia) ltac:(lia) ltac:(lia)) as Bup.
  pose proof (prefix_sum_value_bounds__prefix_sum_safety matrix_data n
    i (j - 1) Hmat ltac:(lia) ltac:(lia) ltac:(lia)) as Bleft.
  pose proof (prefix_sum_value_bounds__prefix_sum_safety matrix_data n
    (i - 1) (j - 1) Hmat ltac:(lia) ltac:(lia) ltac:(lia)) as Bdiag.
  pose proof (Hmat ((i - 1) * n + j - 1) ltac:(nia)) as Bcell.
  replace (i * S + j - S) with ((i - 1) * S + j) by ring.
  try replace (i * S + j - 1) with (i * S + (j - 1)) by ring.
  try replace ((i - 1) * S + j - 1) with ((i - 1) * S + (j - 1)) by ring.
  rewrite Hup.
  try rewrite Hleft.
  try rewrite Hdiag.

  lia.
Qed.

Lemma proof_of_solver_safety_wit_13 : solver_safety_wit_13.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_13_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_13_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_16_split_goal_1 : solver_safety_wit_16_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : MatrixValuesBounded matrix_data n |- _ =>
    pose proof (H (((i - 1) * n + j) - 1) ltac:(nia)) as Hcell
  end.
  match goal with H : PrefixTables matrix_data sum_l row_l col_l n S (i * S + j) |- _ =>
    destruct H as [_ [_ [_ [_ Hprefix]]]]
  end.
  pose proof (Hprefix (i - 1) j ltac:(lia) ltac:(lia) ltac:(nia)) as Hup.
  pose proof (Hprefix i (j - 1) ltac:(lia) ltac:(lia) ltac:(nia)) as Hleft.
  pose proof (Hprefix (i - 1) (j - 1) ltac:(lia) ltac:(lia) ltac:(nia)) as Hdiag.
  destruct Hup as [_ [Hup _]].
  destruct Hleft as [_ [Hleft _]].
  destruct Hdiag as [_ [Hdiag _]].
  replace (i * S + j - S) with ((i - 1) * S + j) by ring.
  replace (i * S + j - 1) with (i * S + (j - 1)) by ring.
  replace ((i - 1) * S + j - 1) with ((i - 1) * S + (j - 1)) by ring.
  rewrite ?Hup, ?Hleft, ?Hdiag.
  pose proof (prefix_row_value_bounds__prefix_row_safety matrix_data n (i - 1) j ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia)) as Bup.
  pose proof (prefix_row_value_bounds__prefix_row_safety matrix_data n i (j - 1) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia)) as Bleft.
  pose proof (prefix_row_value_bounds__prefix_row_safety matrix_data n (i - 1) (j - 1) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia)) as Bdiag.

  nia.
Qed.

Lemma proof_of_solver_safety_wit_16_split_goal_2 : solver_safety_wit_16_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : MatrixValuesBounded matrix_data n |- _ =>
    pose proof (H (((i - 1) * n + j) - 1) ltac:(nia)) as Hcell
  end.
  match goal with H : PrefixTables matrix_data sum_l row_l col_l n S (i * S + j) |- _ =>
    destruct H as [_ [_ [_ [_ Hprefix]]]]
  end.
  pose proof (Hprefix (i - 1) j ltac:(lia) ltac:(lia) ltac:(nia)) as Hup.
  pose proof (Hprefix i (j - 1) ltac:(lia) ltac:(lia) ltac:(nia)) as Hleft.
  pose proof (Hprefix (i - 1) (j - 1) ltac:(lia) ltac:(lia) ltac:(nia)) as Hdiag.
  destruct Hup as [_ [Hup _]].
  destruct Hleft as [_ [Hleft _]].
  destruct Hdiag as [_ [Hdiag _]].
  replace (i * S + j - S) with ((i - 1) * S + j) by ring.
  replace (i * S + j - 1) with (i * S + (j - 1)) by ring.
  replace ((i - 1) * S + j - 1) with ((i - 1) * S + (j - 1)) by ring.
  rewrite ?Hup, ?Hleft, ?Hdiag.
  pose proof (prefix_row_value_bounds__prefix_row_safety matrix_data n (i - 1) j ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia)) as Bup.
  pose proof (prefix_row_value_bounds__prefix_row_safety matrix_data n i (j - 1) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia)) as Bleft.
  pose proof (prefix_row_value_bounds__prefix_row_safety matrix_data n (i - 1) (j - 1) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia)) as Bdiag.

  nia.
Qed.

Lemma proof_of_solver_safety_wit_16 : solver_safety_wit_16.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_16_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_16_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_17_split_goal_1 : solver_safety_wit_17_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : MatrixValuesBounded matrix_data n |- _ =>
    pose proof (H (((i - 1) * n + j) - 1) ltac:(nia)) as Hcell
  end.
  match goal with H : PrefixTables matrix_data sum_l row_l col_l n S (i * S + j) |- _ =>
    destruct H as [_ [_ [_ [_ Hprefix]]]]
  end.
  pose proof (Hprefix (i - 1) j ltac:(lia) ltac:(lia) ltac:(nia)) as Hup.
  pose proof (Hprefix i (j - 1) ltac:(lia) ltac:(lia) ltac:(nia)) as Hleft.
  pose proof (Hprefix (i - 1) (j - 1) ltac:(lia) ltac:(lia) ltac:(nia)) as Hdiag.
  destruct Hup as [_ [Hup _]].
  destruct Hleft as [_ [Hleft _]].
  destruct Hdiag as [_ [Hdiag _]].
  replace (i * S + j - S) with ((i - 1) * S + j) by ring.
  replace (i * S + j - 1) with (i * S + (j - 1)) by ring.
  replace ((i - 1) * S + j - 1) with ((i - 1) * S + (j - 1)) by ring.
  rewrite ?Hup, ?Hleft, ?Hdiag.
  pose proof (prefix_row_value_bounds__prefix_row_safety matrix_data n (i - 1) j ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia)) as Bup.
  pose proof (prefix_row_value_bounds__prefix_row_safety matrix_data n i (j - 1) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia)) as Bleft.
  pose proof (prefix_row_value_bounds__prefix_row_safety matrix_data n (i - 1) (j - 1) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia)) as Bdiag.

  nia.
Qed.

Lemma proof_of_solver_safety_wit_17_split_goal_2 : solver_safety_wit_17_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : MatrixValuesBounded matrix_data n |- _ =>
    pose proof (H (((i - 1) * n + j) - 1) ltac:(nia)) as Hcell
  end.
  match goal with H : PrefixTables matrix_data sum_l row_l col_l n S (i * S + j) |- _ =>
    destruct H as [_ [_ [_ [_ Hprefix]]]]
  end.
  pose proof (Hprefix (i - 1) j ltac:(lia) ltac:(lia) ltac:(nia)) as Hup.
  pose proof (Hprefix i (j - 1) ltac:(lia) ltac:(lia) ltac:(nia)) as Hleft.
  pose proof (Hprefix (i - 1) (j - 1) ltac:(lia) ltac:(lia) ltac:(nia)) as Hdiag.
  destruct Hup as [_ [Hup _]].
  destruct Hleft as [_ [Hleft _]].
  destruct Hdiag as [_ [Hdiag _]].
  replace (i * S + j - S) with ((i - 1) * S + j) by ring.
  replace (i * S + j - 1) with (i * S + (j - 1)) by ring.
  replace ((i - 1) * S + j - 1) with ((i - 1) * S + (j - 1)) by ring.
  rewrite ?Hup, ?Hleft, ?Hdiag.
  pose proof (prefix_row_value_bounds__prefix_row_safety matrix_data n (i - 1) j ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia)) as Bup.
  pose proof (prefix_row_value_bounds__prefix_row_safety matrix_data n i (j - 1) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia)) as Bleft.
  pose proof (prefix_row_value_bounds__prefix_row_safety matrix_data n (i - 1) (j - 1) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia)) as Bdiag.

  nia.
Qed.

Lemma proof_of_solver_safety_wit_17 : solver_safety_wit_17.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_17_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_17_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_18_split_goal_1 : solver_safety_wit_18_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : MatrixValuesBounded matrix_data n |- _ =>
    pose proof (H (((i - 1) * n + j) - 1) ltac:(nia)) as Hcell
  end.
  match goal with H : PrefixTables matrix_data sum_l row_l col_l n S (i * S + j) |- _ =>
    destruct H as [_ [_ [_ [_ Hprefix]]]]
  end.
  pose proof (Hprefix (i - 1) j ltac:(lia) ltac:(lia) ltac:(nia)) as Hup.
  pose proof (Hprefix i (j - 1) ltac:(lia) ltac:(lia) ltac:(nia)) as Hleft.
  pose proof (Hprefix (i - 1) (j - 1) ltac:(lia) ltac:(lia) ltac:(nia)) as Hdiag.
  destruct Hup as [_ [Hup _]].
  destruct Hleft as [_ [Hleft _]].
  destruct Hdiag as [_ [Hdiag _]].
  replace (i * S + j - S) with ((i - 1) * S + j) by ring.
  replace (i * S + j - 1) with (i * S + (j - 1)) by ring.
  replace ((i - 1) * S + j - 1) with ((i - 1) * S + (j - 1)) by ring.
  rewrite ?Hup, ?Hleft, ?Hdiag.
  pose proof (prefix_row_value_bounds__prefix_row_safety matrix_data n (i - 1) j ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia)) as Bup.
  pose proof (prefix_row_value_bounds__prefix_row_safety matrix_data n i (j - 1) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia)) as Bleft.
  pose proof (prefix_row_value_bounds__prefix_row_safety matrix_data n (i - 1) (j - 1) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia)) as Bdiag.

  nia.
Qed.

Lemma proof_of_solver_safety_wit_18_split_goal_2 : solver_safety_wit_18_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : MatrixValuesBounded matrix_data n |- _ =>
    pose proof (H (((i - 1) * n + j) - 1) ltac:(nia)) as Hcell
  end.
  match goal with H : PrefixTables matrix_data sum_l row_l col_l n S (i * S + j) |- _ =>
    destruct H as [_ [_ [_ [_ Hprefix]]]]
  end.
  pose proof (Hprefix (i - 1) j ltac:(lia) ltac:(lia) ltac:(nia)) as Hup.
  pose proof (Hprefix i (j - 1) ltac:(lia) ltac:(lia) ltac:(nia)) as Hleft.
  pose proof (Hprefix (i - 1) (j - 1) ltac:(lia) ltac:(lia) ltac:(nia)) as Hdiag.
  destruct Hup as [_ [Hup _]].
  destruct Hleft as [_ [Hleft _]].
  destruct Hdiag as [_ [Hdiag _]].
  replace (i * S + j - S) with ((i - 1) * S + j) by ring.
  replace (i * S + j - 1) with (i * S + (j - 1)) by ring.
  replace ((i - 1) * S + j - 1) with ((i - 1) * S + (j - 1)) by ring.
  rewrite ?Hup, ?Hleft, ?Hdiag.
  pose proof (prefix_row_value_bounds__prefix_row_safety matrix_data n (i - 1) j ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia)) as Bup.
  pose proof (prefix_row_value_bounds__prefix_row_safety matrix_data n i (j - 1) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia)) as Bleft.
  pose proof (prefix_row_value_bounds__prefix_row_safety matrix_data n (i - 1) (j - 1) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia)) as Bdiag.

  nia.
Qed.

Lemma proof_of_solver_safety_wit_18 : solver_safety_wit_18.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_18_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_18_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_19_split_goal_1 : solver_safety_wit_19_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : MatrixValuesBounded matrix_data n |- _ =>
    pose proof (H (((i - 1) * n + j) - 1) ltac:(nia)) as Hcell
  end.
  match goal with H : PrefixTables matrix_data sum_l row_l col_l n S (i * S + j) |- _ =>
    destruct H as [_ [_ [_ [_ Hprefix]]]]
  end.
  pose proof (Hprefix (i - 1) j ltac:(lia) ltac:(lia) ltac:(nia)) as Hup.
  pose proof (Hprefix i (j - 1) ltac:(lia) ltac:(lia) ltac:(nia)) as Hleft.
  pose proof (Hprefix (i - 1) (j - 1) ltac:(lia) ltac:(lia) ltac:(nia)) as Hdiag.
  destruct Hup as [_ [Hup _]].
  destruct Hleft as [_ [Hleft _]].
  destruct Hdiag as [_ [Hdiag _]].
  replace (i * S + j - S) with ((i - 1) * S + j) by ring.
  replace (i * S + j - 1) with (i * S + (j - 1)) by ring.
  replace ((i - 1) * S + j - 1) with ((i - 1) * S + (j - 1)) by ring.
  rewrite ?Hup, ?Hleft, ?Hdiag.
  pose proof (prefix_row_value_bounds__prefix_row_safety matrix_data n (i - 1) j ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia)) as Bup.
  pose proof (prefix_row_value_bounds__prefix_row_safety matrix_data n i (j - 1) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia)) as Bleft.
  pose proof (prefix_row_value_bounds__prefix_row_safety matrix_data n (i - 1) (j - 1) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia)) as Bdiag.

  nia.
Qed.

Lemma proof_of_solver_safety_wit_19_split_goal_2 : solver_safety_wit_19_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : MatrixValuesBounded matrix_data n |- _ =>
    pose proof (H (((i - 1) * n + j) - 1) ltac:(nia)) as Hcell
  end.
  match goal with H : PrefixTables matrix_data sum_l row_l col_l n S (i * S + j) |- _ =>
    destruct H as [_ [_ [_ [_ Hprefix]]]]
  end.
  pose proof (Hprefix (i - 1) j ltac:(lia) ltac:(lia) ltac:(nia)) as Hup.
  pose proof (Hprefix i (j - 1) ltac:(lia) ltac:(lia) ltac:(nia)) as Hleft.
  pose proof (Hprefix (i - 1) (j - 1) ltac:(lia) ltac:(lia) ltac:(nia)) as Hdiag.
  destruct Hup as [_ [Hup _]].
  destruct Hleft as [_ [Hleft _]].
  destruct Hdiag as [_ [Hdiag _]].
  replace (i * S + j - S) with ((i - 1) * S + j) by ring.
  replace (i * S + j - 1) with (i * S + (j - 1)) by ring.
  replace ((i - 1) * S + j - 1) with ((i - 1) * S + (j - 1)) by ring.
  rewrite ?Hup, ?Hleft, ?Hdiag.
  pose proof (prefix_row_value_bounds__prefix_row_safety matrix_data n (i - 1) j ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia)) as Bup.
  pose proof (prefix_row_value_bounds__prefix_row_safety matrix_data n i (j - 1) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia)) as Bleft.
  pose proof (prefix_row_value_bounds__prefix_row_safety matrix_data n (i - 1) (j - 1) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia)) as Bdiag.

  nia.
Qed.

Lemma proof_of_solver_safety_wit_19 : solver_safety_wit_19.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_19_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_19_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_22_split_goal_1 : solver_safety_wit_22_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : MatrixValuesBounded matrix_data n |- _ =>
    pose proof (H (((i - 1) * n + j) - 1) ltac:(nia)) as Hcell;
    pose proof (prefix_col_value_bounds__prefix_col_safety matrix_data n (i - 1) j H ltac:(lia) ltac:(lia) ltac:(lia)) as Hb1;
    pose proof (prefix_col_value_bounds__prefix_col_safety matrix_data n i (j - 1) H ltac:(lia) ltac:(lia) ltac:(lia)) as Hb2;
    pose proof (prefix_col_value_bounds__prefix_col_safety matrix_data n (i - 1) (j - 1) H ltac:(lia) ltac:(lia) ltac:(lia)) as Hb3
  end.
  match goal with H : PrefixTables _ _ _ _ _ _ _ |- _ =>
    destruct H as [_ [_ [_ [_ Hlookup]]]]
  end.
  pose proof (Hlookup (i - 1) j ltac:(lia) ltac:(lia) ltac:(nia)) as [_ [_ He1]].
  pose proof (Hlookup i (j - 1) ltac:(lia) ltac:(lia) ltac:(nia)) as [_ [_ He2]].
  pose proof (Hlookup (i - 1) (j - 1) ltac:(lia) ltac:(lia) ltac:(nia)) as [_ [_ He3]].
  replace (i * S + j - S) with ((i - 1) * S + j) by ring.
  replace (i * S + j - 1) with (i * S + (j - 1)) by ring.
  replace ((i - 1) * S + j - 1) with ((i - 1) * S + (j - 1)) by ring.
  try rewrite He1; try rewrite He2; try rewrite He3.

  nia.
Qed.

Lemma proof_of_solver_safety_wit_22_split_goal_2 : solver_safety_wit_22_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : MatrixValuesBounded matrix_data n |- _ =>
    pose proof (H (((i - 1) * n + j) - 1) ltac:(nia)) as Hcell;
    pose proof (prefix_col_value_bounds__prefix_col_safety matrix_data n (i - 1) j H ltac:(lia) ltac:(lia) ltac:(lia)) as Hb1;
    pose proof (prefix_col_value_bounds__prefix_col_safety matrix_data n i (j - 1) H ltac:(lia) ltac:(lia) ltac:(lia)) as Hb2;
    pose proof (prefix_col_value_bounds__prefix_col_safety matrix_data n (i - 1) (j - 1) H ltac:(lia) ltac:(lia) ltac:(lia)) as Hb3
  end.
  match goal with H : PrefixTables _ _ _ _ _ _ _ |- _ =>
    destruct H as [_ [_ [_ [_ Hlookup]]]]
  end.
  pose proof (Hlookup (i - 1) j ltac:(lia) ltac:(lia) ltac:(nia)) as [_ [_ He1]].
  pose proof (Hlookup i (j - 1) ltac:(lia) ltac:(lia) ltac:(nia)) as [_ [_ He2]].
  pose proof (Hlookup (i - 1) (j - 1) ltac:(lia) ltac:(lia) ltac:(nia)) as [_ [_ He3]].
  replace (i * S + j - S) with ((i - 1) * S + j) by ring.
  replace (i * S + j - 1) with (i * S + (j - 1)) by ring.
  replace ((i - 1) * S + j - 1) with ((i - 1) * S + (j - 1)) by ring.
  try rewrite He1; try rewrite He2; try rewrite He3.

  nia.
Qed.

Lemma proof_of_solver_safety_wit_22 : solver_safety_wit_22.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_22_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_22_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_23_split_goal_1 : solver_safety_wit_23_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : MatrixValuesBounded matrix_data n |- _ =>
    pose proof (H (((i - 1) * n + j) - 1) ltac:(nia)) as Hcell;
    pose proof (prefix_col_value_bounds__prefix_col_safety matrix_data n (i - 1) j H ltac:(lia) ltac:(lia) ltac:(lia)) as Hb1;
    pose proof (prefix_col_value_bounds__prefix_col_safety matrix_data n i (j - 1) H ltac:(lia) ltac:(lia) ltac:(lia)) as Hb2;
    pose proof (prefix_col_value_bounds__prefix_col_safety matrix_data n (i - 1) (j - 1) H ltac:(lia) ltac:(lia) ltac:(lia)) as Hb3
  end.
  match goal with H : PrefixTables _ _ _ _ _ _ _ |- _ =>
    destruct H as [_ [_ [_ [_ Hlookup]]]]
  end.
  pose proof (Hlookup (i - 1) j ltac:(lia) ltac:(lia) ltac:(nia)) as [_ [_ He1]].
  pose proof (Hlookup i (j - 1) ltac:(lia) ltac:(lia) ltac:(nia)) as [_ [_ He2]].
  pose proof (Hlookup (i - 1) (j - 1) ltac:(lia) ltac:(lia) ltac:(nia)) as [_ [_ He3]].
  replace (i * S + j - S) with ((i - 1) * S + j) by ring.
  replace (i * S + j - 1) with (i * S + (j - 1)) by ring.
  replace ((i - 1) * S + j - 1) with ((i - 1) * S + (j - 1)) by ring.
  try rewrite He1; try rewrite He2; try rewrite He3.

  nia.
Qed.

Lemma proof_of_solver_safety_wit_23_split_goal_2 : solver_safety_wit_23_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : MatrixValuesBounded matrix_data n |- _ =>
    pose proof (H (((i - 1) * n + j) - 1) ltac:(nia)) as Hcell;
    pose proof (prefix_col_value_bounds__prefix_col_safety matrix_data n (i - 1) j H ltac:(lia) ltac:(lia) ltac:(lia)) as Hb1;
    pose proof (prefix_col_value_bounds__prefix_col_safety matrix_data n i (j - 1) H ltac:(lia) ltac:(lia) ltac:(lia)) as Hb2;
    pose proof (prefix_col_value_bounds__prefix_col_safety matrix_data n (i - 1) (j - 1) H ltac:(lia) ltac:(lia) ltac:(lia)) as Hb3
  end.
  match goal with H : PrefixTables _ _ _ _ _ _ _ |- _ =>
    destruct H as [_ [_ [_ [_ Hlookup]]]]
  end.
  pose proof (Hlookup (i - 1) j ltac:(lia) ltac:(lia) ltac:(nia)) as [_ [_ He1]].
  pose proof (Hlookup i (j - 1) ltac:(lia) ltac:(lia) ltac:(nia)) as [_ [_ He2]].
  pose proof (Hlookup (i - 1) (j - 1) ltac:(lia) ltac:(lia) ltac:(nia)) as [_ [_ He3]].
  replace (i * S + j - S) with ((i - 1) * S + j) by ring.
  replace (i * S + j - 1) with (i * S + (j - 1)) by ring.
  replace ((i - 1) * S + j - 1) with ((i - 1) * S + (j - 1)) by ring.
  try rewrite He1; try rewrite He2; try rewrite He3.

  nia.
Qed.

Lemma proof_of_solver_safety_wit_23 : solver_safety_wit_23.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_23_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_23_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_24_split_goal_1 : solver_safety_wit_24_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : MatrixValuesBounded matrix_data n |- _ =>
    pose proof (H (((i - 1) * n + j) - 1) ltac:(nia)) as Hcell;
    pose proof (prefix_col_value_bounds__prefix_col_safety matrix_data n (i - 1) j H ltac:(lia) ltac:(lia) ltac:(lia)) as Hb1;
    pose proof (prefix_col_value_bounds__prefix_col_safety matrix_data n i (j - 1) H ltac:(lia) ltac:(lia) ltac:(lia)) as Hb2;
    pose proof (prefix_col_value_bounds__prefix_col_safety matrix_data n (i - 1) (j - 1) H ltac:(lia) ltac:(lia) ltac:(lia)) as Hb3
  end.
  match goal with H : PrefixTables _ _ _ _ _ _ _ |- _ =>
    destruct H as [_ [_ [_ [_ Hlookup]]]]
  end.
  pose proof (Hlookup (i - 1) j ltac:(lia) ltac:(lia) ltac:(nia)) as [_ [_ He1]].
  pose proof (Hlookup i (j - 1) ltac:(lia) ltac:(lia) ltac:(nia)) as [_ [_ He2]].
  pose proof (Hlookup (i - 1) (j - 1) ltac:(lia) ltac:(lia) ltac:(nia)) as [_ [_ He3]].
  replace (i * S + j - S) with ((i - 1) * S + j) by ring.
  replace (i * S + j - 1) with (i * S + (j - 1)) by ring.
  replace ((i - 1) * S + j - 1) with ((i - 1) * S + (j - 1)) by ring.
  try rewrite He1; try rewrite He2; try rewrite He3.

  nia.
Qed.

Lemma proof_of_solver_safety_wit_24_split_goal_2 : solver_safety_wit_24_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : MatrixValuesBounded matrix_data n |- _ =>
    pose proof (H (((i - 1) * n + j) - 1) ltac:(nia)) as Hcell;
    pose proof (prefix_col_value_bounds__prefix_col_safety matrix_data n (i - 1) j H ltac:(lia) ltac:(lia) ltac:(lia)) as Hb1;
    pose proof (prefix_col_value_bounds__prefix_col_safety matrix_data n i (j - 1) H ltac:(lia) ltac:(lia) ltac:(lia)) as Hb2;
    pose proof (prefix_col_value_bounds__prefix_col_safety matrix_data n (i - 1) (j - 1) H ltac:(lia) ltac:(lia) ltac:(lia)) as Hb3
  end.
  match goal with H : PrefixTables _ _ _ _ _ _ _ |- _ =>
    destruct H as [_ [_ [_ [_ Hlookup]]]]
  end.
  pose proof (Hlookup (i - 1) j ltac:(lia) ltac:(lia) ltac:(nia)) as [_ [_ He1]].
  pose proof (Hlookup i (j - 1) ltac:(lia) ltac:(lia) ltac:(nia)) as [_ [_ He2]].
  pose proof (Hlookup (i - 1) (j - 1) ltac:(lia) ltac:(lia) ltac:(nia)) as [_ [_ He3]].
  replace (i * S + j - S) with ((i - 1) * S + j) by ring.
  replace (i * S + j - 1) with (i * S + (j - 1)) by ring.
  replace ((i - 1) * S + j - 1) with ((i - 1) * S + (j - 1)) by ring.
  try rewrite He1; try rewrite He2; try rewrite He3.

  nia.
Qed.

Lemma proof_of_solver_safety_wit_24 : solver_safety_wit_24.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_24_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_24_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_25_split_goal_1 : solver_safety_wit_25_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : MatrixValuesBounded matrix_data n |- _ =>
    pose proof (H (((i - 1) * n + j) - 1) ltac:(nia)) as Hcell;
    pose proof (prefix_col_value_bounds__prefix_col_safety matrix_data n (i - 1) j H ltac:(lia) ltac:(lia) ltac:(lia)) as Hb1;
    pose proof (prefix_col_value_bounds__prefix_col_safety matrix_data n i (j - 1) H ltac:(lia) ltac:(lia) ltac:(lia)) as Hb2;
    pose proof (prefix_col_value_bounds__prefix_col_safety matrix_data n (i - 1) (j - 1) H ltac:(lia) ltac:(lia) ltac:(lia)) as Hb3
  end.
  match goal with H : PrefixTables _ _ _ _ _ _ _ |- _ =>
    destruct H as [_ [_ [_ [_ Hlookup]]]]
  end.
  pose proof (Hlookup (i - 1) j ltac:(lia) ltac:(lia) ltac:(nia)) as [_ [_ He1]].
  pose proof (Hlookup i (j - 1) ltac:(lia) ltac:(lia) ltac:(nia)) as [_ [_ He2]].
  pose proof (Hlookup (i - 1) (j - 1) ltac:(lia) ltac:(lia) ltac:(nia)) as [_ [_ He3]].
  replace (i * S + j - S) with ((i - 1) * S + j) by ring.
  replace (i * S + j - 1) with (i * S + (j - 1)) by ring.
  replace ((i - 1) * S + j - 1) with ((i - 1) * S + (j - 1)) by ring.
  try rewrite He1; try rewrite He2; try rewrite He3.

  nia.
Qed.

Lemma proof_of_solver_safety_wit_25_split_goal_2 : solver_safety_wit_25_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : MatrixValuesBounded matrix_data n |- _ =>
    pose proof (H (((i - 1) * n + j) - 1) ltac:(nia)) as Hcell;
    pose proof (prefix_col_value_bounds__prefix_col_safety matrix_data n (i - 1) j H ltac:(lia) ltac:(lia) ltac:(lia)) as Hb1;
    pose proof (prefix_col_value_bounds__prefix_col_safety matrix_data n i (j - 1) H ltac:(lia) ltac:(lia) ltac:(lia)) as Hb2;
    pose proof (prefix_col_value_bounds__prefix_col_safety matrix_data n (i - 1) (j - 1) H ltac:(lia) ltac:(lia) ltac:(lia)) as Hb3
  end.
  match goal with H : PrefixTables _ _ _ _ _ _ _ |- _ =>
    destruct H as [_ [_ [_ [_ Hlookup]]]]
  end.
  pose proof (Hlookup (i - 1) j ltac:(lia) ltac:(lia) ltac:(nia)) as [_ [_ He1]].
  pose proof (Hlookup i (j - 1) ltac:(lia) ltac:(lia) ltac:(nia)) as [_ [_ He2]].
  pose proof (Hlookup (i - 1) (j - 1) ltac:(lia) ltac:(lia) ltac:(nia)) as [_ [_ He3]].
  replace (i * S + j - S) with ((i - 1) * S + j) by ring.
  replace (i * S + j - 1) with (i * S + (j - 1)) by ring.
  replace ((i - 1) * S + j - 1) with ((i - 1) * S + (j - 1)) by ring.
  try rewrite He1; try rewrite He2; try rewrite He3.

  nia.
Qed.

Lemma proof_of_solver_safety_wit_25 : solver_safety_wit_25.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_25_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_25_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_50_split_goal_1 : solver_safety_wit_50_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (dump_pre_spatial;
   unfold QueryArithmeticSafe in *;
   repeat match goal with
   | H : ?v = RectLookup _ _ _ _ _ _ |- _ => rewrite <- H in *; clear H
   end;
   cbn beta zeta in *;
   change (retval <= 4000000000000) in PreH9;
   nia).
Qed.

Lemma proof_of_solver_safety_wit_50_split_goal_2 : solver_safety_wit_50_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (dump_pre_spatial;
   unfold QueryArithmeticSafe in *;
   repeat match goal with
   | H : ?v = RectLookup _ _ _ _ _ _ |- _ => rewrite <- H in *; clear H
   end;
   cbn beta zeta in *;
   change (retval <= 4000000000000) in PreH9;
   nia).
Qed.

Lemma proof_of_solver_safety_wit_50 : solver_safety_wit_50.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_50_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_50_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_51_split_goal_1 : solver_safety_wit_51_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (dump_pre_spatial;
   unfold QueryArithmeticSafe in *;
   repeat match goal with
   | H : ?v = RectLookup _ _ _ _ _ _ |- _ => rewrite <- H in *; clear H
   end;
   cbn beta zeta in *;
   change (retval <= 4000000000000) in PreH9;
   nia).
Qed.

Lemma proof_of_solver_safety_wit_51_split_goal_2 : solver_safety_wit_51_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (dump_pre_spatial;
   unfold QueryArithmeticSafe in *;
   repeat match goal with
   | H : ?v = RectLookup _ _ _ _ _ _ |- _ => rewrite <- H in *; clear H
   end;
   cbn beta zeta in *;
   change (retval <= 4000000000000) in PreH9;
   nia).
Qed.

Lemma proof_of_solver_safety_wit_51 : solver_safety_wit_51.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_51_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_51_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_53_split_goal_1 : solver_safety_wit_53_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (dump_pre_spatial;
   unfold QueryArithmeticSafe in *;
   repeat match goal with
   | H : ?v = RectLookup _ _ _ _ _ _ |- _ => rewrite <- H in *; clear H
   end;
   cbn beta zeta in *;
   change (retval <= 4000000000000) in PreH9;
   nia).
Qed.

Lemma proof_of_solver_safety_wit_53_split_goal_2 : solver_safety_wit_53_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (dump_pre_spatial;
   unfold QueryArithmeticSafe in *;
   repeat match goal with
   | H : ?v = RectLookup _ _ _ _ _ _ |- _ => rewrite <- H in *; clear H
   end;
   cbn beta zeta in *;
   change (retval <= 4000000000000) in PreH9;
   nia).
Qed.

Lemma proof_of_solver_safety_wit_53 : solver_safety_wit_53.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_53_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_53_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_54_split_goal_1 : solver_safety_wit_54_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (dump_pre_spatial;
   unfold QueryArithmeticSafe in *;
   repeat match goal with
   | H : ?v = RectLookup _ _ _ _ _ _ |- _ => rewrite <- H in *; clear H
   end;
   cbn beta zeta in *;
   change (retval <= 4000000000000) in PreH9;
   nia).
Qed.

Lemma proof_of_solver_safety_wit_54_split_goal_2 : solver_safety_wit_54_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (dump_pre_spatial;
   unfold QueryArithmeticSafe in *;
   repeat match goal with
   | H : ?v = RectLookup _ _ _ _ _ _ |- _ => rewrite <- H in *; clear H
   end;
   cbn beta zeta in *;
   change (retval <= 4000000000000) in PreH9;
   nia).
Qed.

Lemma proof_of_solver_safety_wit_54 : solver_safety_wit_54.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_54_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_54_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_55_split_goal_1 : solver_safety_wit_55_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (dump_pre_spatial;
   unfold QueryArithmeticSafe in *;
   repeat match goal with
   | H : ?v = RectLookup _ _ _ _ _ _ |- _ => rewrite <- H in *; clear H
   end;
   cbn beta zeta in *;
   change (retval <= 4000000000000) in PreH9;
   nia).
Qed.

Lemma proof_of_solver_safety_wit_55_split_goal_2 : solver_safety_wit_55_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (dump_pre_spatial;
   unfold QueryArithmeticSafe in *;
   repeat match goal with
   | H : ?v = RectLookup _ _ _ _ _ _ |- _ => rewrite <- H in *; clear H
   end;
   cbn beta zeta in *;
   change (retval <= 4000000000000) in PreH9;
   nia).
Qed.

Lemma proof_of_solver_safety_wit_55 : solver_safety_wit_55.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_55_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_55_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_56_split_goal_1 : solver_safety_wit_56_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (dump_pre_spatial;
   unfold QueryArithmeticSafe in *;
   repeat match goal with
   | H : ?v = RectLookup _ _ _ _ _ _ |- _ => rewrite <- H in *; clear H
   end;
   cbn beta zeta in *;
   change (retval <= 4000000000000) in PreH9;
   nia).
Qed.

Lemma proof_of_solver_safety_wit_56_split_goal_2 : solver_safety_wit_56_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (dump_pre_spatial;
   unfold QueryArithmeticSafe in *;
   repeat match goal with
   | H : ?v = RectLookup _ _ _ _ _ _ |- _ => rewrite <- H in *; clear H
   end;
   cbn beta zeta in *;
   change (retval <= 4000000000000) in PreH9;
   nia).
Qed.

Lemma proof_of_solver_safety_wit_56 : solver_safety_wit_56.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_56_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_56_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_1_split_goal_1 : solver_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold repeat_Z.
  rewrite Z.mul_1_l.
  apply prefix_tables_repeat_zero_initial__prefix_init_boundary.
  assumption.
Qed.

Lemma proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_2_split_goal_1 : solver_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst S.
  apply prefix_tables_extend_zero_column__prefix_init_boundary; auto; lia.
Qed.

Lemma proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_3_split_goal_1 : solver_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_3_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_4_split_goal_1 : solver_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_solver_entail_wit_4_split_goal_2 : solver_entail_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_solver_entail_wit_4_split_goal_3 : solver_entail_wit_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_solver_entail_wit_4_split_goal_4 : solver_entail_wit_4_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_4_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_4_split_goal_3.
  - Goal_apply proof_of_solver_entail_wit_4_split_goal_4.
Qed.

Lemma proof_of_solver_entail_wit_5_split_goal_1 : solver_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst S.
  replace ((i + 1) * (n + 1)) with (i * (n + 1) + j) by nia.
  assumption.
Qed.

Lemma proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_entail_wit_5_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_6_split_goal_1 : solver_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst S.
  apply prefix_tables_replace_step__prefix_transition; auto; lia.
Qed.

Lemma proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_entail_wit_6_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_7_split_goal_1 : solver_entail_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst S.
  assert (Hi : i = n + 1) by lia.
  subst i.
  apply full_prefix_tables_imply_tables_ready__tables_ready; auto; lia.
Qed.

Lemma proof_of_solver_entail_wit_7 : solver_entail_wit_7.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_entail_wit_7_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_8_split_goal_1 : solver_entail_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold OutputPrefix. split; [reflexivity |].
  change (Forall2 (FlattenedWeightedSum matrix_data n) nil nil).
  constructor.
Qed.

Lemma proof_of_solver_entail_wit_8 : solver_entail_wit_8.
Proof. aggressive_pre_process. Goal_apply proof_of_solver_entail_wit_8_split_goal_1. Qed.

Lemma proof_of_solver_entail_wit_9_split_goal_1 : solver_entail_wit_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (raw_queries_encode_nth__query_setup
    queries_data raw_queries n i ltac:(lia) PreH12 PreH11) as Hraw.
  destruct Hraw as
    (Hx1 & Hy1 & Hx2 & Hy2 & Hxb & Hx2b & Hyb & Hy2b).
  subst S.
  unfold TablesReady in PreH15.
  destruct PreH15 as (_ & _ & _ & _ & _ & _ & _ & Hsafe).
  apply Hsafe.
  - rewrite Hx1, Hx2. lia.
  - rewrite Hx2. lia.
  - rewrite Hy1, Hy2. lia.
  - rewrite Hy2. lia.
Qed.

Lemma proof_of_solver_entail_wit_9_split_goal_2 : solver_entail_wit_9_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst S.
  unfold TablesReady in PreH15.
  tauto.
Qed.

Lemma proof_of_solver_entail_wit_9_split_goal_3 : solver_entail_wit_9_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst S.
  unfold TablesReady in PreH15.
  tauto.
Qed.

Lemma proof_of_solver_entail_wit_9_split_goal_4 : solver_entail_wit_9_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst S.
  unfold TablesReady in PreH15.
  tauto.
Qed.

Lemma proof_of_solver_entail_wit_9_split_goal_5 : solver_entail_wit_9_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst S.
  unfold TablesReady in PreH15.
  tauto.
Qed.

Lemma proof_of_solver_entail_wit_9_split_goal_6 : solver_entail_wit_9_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst S.
  unfold TablesReady in PreH15.
  tauto.
Qed.

Lemma proof_of_solver_entail_wit_9_split_goal_7 : solver_entail_wit_9_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst S.
  unfold TablesReady in PreH15.
  tauto.
Qed.

Lemma proof_of_solver_entail_wit_9_split_goal_8 : solver_entail_wit_9_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (raw_queries_encode_nth__query_setup
    queries_data raw_queries n i ltac:(lia) PreH12 PreH11) as Hraw.
  destruct Hraw as
    (_ & _ & _ & Hy2 & _ & _ & _ & Hy2b).
  rewrite Hy2.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_9_split_goal_9 : solver_entail_wit_9_split_goal_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (raw_queries_encode_nth__query_setup
    queries_data raw_queries n i ltac:(lia) PreH12 PreH11) as Hraw.
  destruct Hraw as
    (_ & Hy1 & _ & Hy2 & _ & _ & Hyb & _).
  rewrite Hy1, Hy2.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_9_split_goal_10 : solver_entail_wit_9_split_goal_10.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (raw_queries_encode_nth__query_setup
    queries_data raw_queries n i ltac:(lia) PreH12 PreH11) as Hraw.
  destruct Hraw as
    (_ & Hy1 & _ & _ & _ & _ & Hyb & _).
  rewrite Hy1.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_9_split_goal_11 : solver_entail_wit_9_split_goal_11.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (raw_queries_encode_nth__query_setup
    queries_data raw_queries n i ltac:(lia) PreH12 PreH11) as Hraw.
  destruct Hraw as
    (_ & _ & Hx2 & _ & _ & Hx2b & _ & _).
  rewrite Hx2.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_9_split_goal_12 : solver_entail_wit_9_split_goal_12.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (raw_queries_encode_nth__query_setup
    queries_data raw_queries n i ltac:(lia) PreH12 PreH11) as Hraw.
  destruct Hraw as
    (Hx1 & _ & Hx2 & _ & Hxb & _ & _ & _).
  rewrite Hx1, Hx2.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_9_split_goal_13 : solver_entail_wit_9_split_goal_13.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (raw_queries_encode_nth__query_setup
    queries_data raw_queries n i ltac:(lia) PreH12 PreH11) as Hraw.
  destruct Hraw as
    (Hx1 & _ & _ & _ & Hxb & _ & _ & _).
  rewrite Hx1.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_9_split_goal_14 : solver_entail_wit_9_split_goal_14.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (raw_queries_encode_nth__query_setup
    queries_data raw_queries n i ltac:(lia) PreH12 PreH11) as Hraw.
  destruct Hraw as (_ & _ & _ & Hy2 & _).
  rewrite (Znth_indep queries_data i (@inhabitant _ H0)
    (0, 0, 0, 0)) by lia.
  exact Hy2.
Qed.

Lemma proof_of_solver_entail_wit_9_split_goal_15 : solver_entail_wit_9_split_goal_15.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (raw_queries_encode_nth__query_setup
    queries_data raw_queries n i ltac:(lia) PreH12 PreH11) as Hraw.
  destruct Hraw as (_ & _ & Hx2 & _).
  rewrite (Znth_indep queries_data i (@inhabitant _ H0)
    (0, 0, 0, 0)) by lia.
  exact Hx2.
Qed.

Lemma proof_of_solver_entail_wit_9_split_goal_16 : solver_entail_wit_9_split_goal_16.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (raw_queries_encode_nth__query_setup
    queries_data raw_queries n i ltac:(lia) PreH12 PreH11) as Hraw.
  destruct Hraw as (_ & Hy1 & _).
  rewrite (Znth_indep queries_data i (@inhabitant _ H0)
    (0, 0, 0, 0)) by lia.
  exact Hy1.
Qed.

Lemma proof_of_solver_entail_wit_9_split_goal_17 : solver_entail_wit_9_split_goal_17.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (raw_queries_encode_nth__query_setup
    queries_data raw_queries n i ltac:(lia) PreH12 PreH11) as Hraw.
  destruct Hraw as (Hx1 & _).
  rewrite (Znth_indep queries_data i (@inhabitant _ H0)
    (0, 0, 0, 0)) by lia.
  exact Hx1.
Qed.

Lemma proof_of_solver_entail_wit_9 : solver_entail_wit_9.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_9_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_9_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_9_split_goal_3.
  - Goal_apply proof_of_solver_entail_wit_9_split_goal_4.
  - Goal_apply proof_of_solver_entail_wit_9_split_goal_5.
  - Goal_apply proof_of_solver_entail_wit_9_split_goal_6.
  - Goal_apply proof_of_solver_entail_wit_9_split_goal_7.
  - Goal_apply proof_of_solver_entail_wit_9_split_goal_8.
  - Goal_apply proof_of_solver_entail_wit_9_split_goal_9.
  - Goal_apply proof_of_solver_entail_wit_9_split_goal_10.
  - Goal_apply proof_of_solver_entail_wit_9_split_goal_11.
  - Goal_apply proof_of_solver_entail_wit_9_split_goal_12.
  - Goal_apply proof_of_solver_entail_wit_9_split_goal_13.
  - Goal_apply proof_of_solver_entail_wit_9_split_goal_14.
  - Goal_apply proof_of_solver_entail_wit_9_split_goal_15.
  - Goal_apply proof_of_solver_entail_wit_9_split_goal_16.
  - Goal_apply proof_of_solver_entail_wit_9_split_goal_17.
Qed.

Lemma proof_of_solver_entail_wit_10_split_goal_1 : solver_entail_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply output_prefix_snoc__output_step with (d := inhabitant).
  - assumption.
  - lia.
  - assert (Hquery : Znth i queries_data inhabitant = (x1 - 1, y1 - 1, x2 - 1, y2 - 1)).
    { destruct (Znth i queries_data inhabitant) as [[[a b] c] d] eqn:Hq.
      cbv [zquad_1 zquad_2 zquad_3 zquad_4 fst snd] in PreH23, PreH24, PreH25, PreH26.
      repeat f_equal; lia. }
    rewrite Hquery.
    repeat match goal with
    | H : ?v = RectLookup _ _ _ _ _ _ |- _ => rewrite H
    end.
    eapply rectlookup_weighted_flattened_sum__output_step; try lia.
    match goal with
    | H : TablesReady _ _ _ _ _ _ |- _ => exact (proj1 H)
    end.
Qed.

Lemma proof_of_solver_entail_wit_10 : solver_entail_wit_10.
Proof. aggressive_pre_process. Goal_apply proof_of_solver_entail_wit_10_split_goal_1. Qed.

Lemma proof_of_solver_return_wit_1_split_goal_1 : solver_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply output_prefix_complete_spec__final_result with (q := i).
  - lia.
  - assumption.
Qed.

Lemma proof_of_solver_return_wit_1 : solver_return_wit_1.
Proof. aggressive_pre_process. Goal_apply proof_of_solver_return_wit_1_split_goal_1. Qed.

Lemma proof_of_solver_partial_solve_wit_21_pure_split_goal_1 : solver_partial_solve_wit_21_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : TablesReady _ _ _ _ _ _ |- _ =>
    pose proof (proj1 H) as Hprefix
  end.
  unfold PrefixTables in Hprefix.
  destruct Hprefix as [Hs [Hr [Hc _]]].
  congruence.
Qed.

Lemma proof_of_solver_partial_solve_wit_21_pure : solver_partial_solve_wit_21_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_21_pure_split_goal_1.
Qed.

Lemma proof_of_solver_partial_solve_wit_22_pure_split_goal_1 : solver_partial_solve_wit_22_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : TablesReady _ _ _ _ _ _ |- _ =>
    pose proof (proj1 H) as Hprefix
  end.
  unfold PrefixTables in Hprefix.
  destruct Hprefix as [Hs [Hr [Hc _]]].
  congruence.
Qed.

Lemma proof_of_solver_partial_solve_wit_22_pure : solver_partial_solve_wit_22_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_22_pure_split_goal_1.
Qed.

Lemma proof_of_solver_partial_solve_wit_23_pure_split_goal_1 : solver_partial_solve_wit_23_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_partial_solve_wit_23_pure_split_goal_2 : solver_partial_solve_wit_23_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_partial_solve_wit_23_pure_split_goal_3 : solver_partial_solve_wit_23_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : TablesReady _ _ _ _ _ _ |- _ =>
    pose proof (proj1 H) as Hprefix
  end.
  unfold PrefixTables in Hprefix.
  destruct Hprefix as [Hs [Hr [Hc _]]].
  congruence.
Qed.

Lemma proof_of_solver_partial_solve_wit_23_pure : solver_partial_solve_wit_23_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_23_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_23_pure_split_goal_2.
  - Goal_apply proof_of_solver_partial_solve_wit_23_pure_split_goal_3.
Qed.

