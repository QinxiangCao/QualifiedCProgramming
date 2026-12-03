From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_LLM.simple_arith Require Import Always_pos_goal.
From SimpleC.EE.QCP_demos_LLM.simple_arith Require Import Always_pos_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.simple_arith.Apos_lib.
Local Open Scope sac.

Lemma proof_of_Always_positive_simple_return_wit_1_split_goal_1 : Always_positive_simple_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold Always_pos.
  destruct (Z.eq_dec a 0); [reflexivity |].
  destruct (Z_ge_lt_dec (b * b - 4 * a * c) 0); [reflexivity |].
  destruct (Z_gt_le_dec a 0); [lia | reflexivity].
Qed.

Lemma proof_of_Always_positive_simple_return_wit_1 : Always_positive_simple_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_Always_positive_simple_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_Always_positive_simple_return_wit_2_split_goal_1 : Always_positive_simple_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hnonneg : 0 <= b * b) by nia.
  pose proof (Z.quot_rem (b * b) 4 ltac:(lia)) as Hdecomp.
  pose proof (Z.rem_bound_pos (b * b) 4 Hnonneg ltac:(lia)) as Hrem.
  assert (Hdisc : b * b < 4 * a * c) by nia.
  unfold Always_pos.
  destruct (Z.eq_dec a 0); [lia |].
  destruct (Z_ge_lt_dec (b * b - 4 * a * c) 0); [lia |].
  destruct (Z_gt_le_dec a 0); [reflexivity | lia].
Qed.

Lemma proof_of_Always_positive_simple_return_wit_2 : Always_positive_simple_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_Always_positive_simple_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_Always_positive_simple_return_wit_3_split_goal_1 : Always_positive_simple_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hnonneg : 0 <= b * b) by nia.
  pose proof (Z.quot_rem (b * b) 4 ltac:(lia)) as Hdecomp.
  pose proof (Z.rem_bound_pos (b * b) 4 Hnonneg ltac:(lia)) as Hrem.
  assert (Hdisc : 4 * a * c <= b * b) by nia.
  unfold Always_pos.
  destruct (Z.eq_dec a 0); [reflexivity |].
  destruct (Z_ge_lt_dec (b * b - 4 * a * c) 0); [reflexivity | lia].
Qed.

Lemma proof_of_Always_positive_simple_return_wit_3 : Always_positive_simple_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_Always_positive_simple_return_wit_3_split_goal_1.
Qed.

Lemma proof_of_Always_positive_simple_return_wit_4_split_goal_1 : Always_positive_simple_return_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_Always_positive_simple_return_wit_4 : Always_positive_simple_return_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_Always_positive_simple_return_wit_4_split_goal_1.
Qed.

Lemma proof_of_Always_positive_entail_wit_2_split_goal_1 : Always_positive_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_Always_positive_entail_wit_2 : Always_positive_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_Always_positive_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_Always_positive_return_wit_1_split_goal_1 : Always_positive_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold Always_pos.
  repeat match goal with
  | |- context [if ?decision then _ else _] => destruct decision
  end; try reflexivity; nia.
Qed.

Lemma proof_of_Always_positive_return_wit_1 : Always_positive_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_Always_positive_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_Always_positive_return_wit_2_split_goal_1 : Always_positive_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold Always_pos.
  repeat match goal with
  | |- context [if ?decision then _ else _] => destruct decision
  end; try reflexivity; nia.
Qed.

Lemma proof_of_Always_positive_return_wit_2 : Always_positive_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_Always_positive_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_Always_positive_return_wit_3_split_goal_1 : Always_positive_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold Always_pos.
  repeat match goal with
  | |- context [if ?decision then _ else _] => destruct decision
  end; try reflexivity; nia.
Qed.

Lemma proof_of_Always_positive_return_wit_3 : Always_positive_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_Always_positive_return_wit_3_split_goal_1.
Qed.

Lemma proof_of_Always_positive_return_wit_4_split_goal_1 : Always_positive_return_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold Always_pos.
  repeat match goal with
  | |- context [if ?decision then _ else _] => destruct decision
  end; try reflexivity; nia.
Qed.

Lemma proof_of_Always_positive_return_wit_4 : Always_positive_return_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_Always_positive_return_wit_4_split_goal_1.
Qed.

Lemma proof_of_Always_positive_return_wit_5_split_goal_1 : Always_positive_return_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_Always_positive_return_wit_5 : Always_positive_return_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_Always_positive_return_wit_5_split_goal_1.
Qed.

