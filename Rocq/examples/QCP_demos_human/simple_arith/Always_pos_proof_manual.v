From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_human.simple_arith Require Import Always_pos_c_program.
#[local] Existing Instance Always_pos_c_program.ProgramCEnv | 0.
From SimpleC.EE.QCP_demos_human.simple_arith Require Import Always_pos_goal.
From SimpleC.EE.QCP_demos_human.simple_arith Require Import Always_pos_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.simple_arith.Apos_lib.
Local Open Scope sac.

Lemma proof_of_Always_positive_simple_return_wit_1_split_goal_1 : Always_positive_simple_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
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
  LLM_pre_process ltac:(lia || nia || int_auto).
  pose proof (Z.quot_rem (b * b) 4 ltac:(lia)) as Hquot.
  pose proof (Z.rem_bound_pos (b * b) 4 ltac:(nia) ltac:(lia)) as Hrem.
  assert (Hdisc : b * b - 4 * a * c < 0) by nia.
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
  LLM_pre_process ltac:(lia || nia || int_auto).
  pose proof (Z.quot_rem (b * b) 4 ltac:(lia)) as Hquot.
  pose proof (Z.rem_bound_pos (b * b) 4 ltac:(nia) ltac:(lia)) as Hrem.
  assert (Hdisc : b * b - 4 * a * c >= 0) by nia.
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
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_Always_positive_simple_return_wit_4 : Always_positive_simple_return_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_Always_positive_simple_return_wit_4_split_goal_1.
Qed.

Lemma proof_of_Always_positive_entail_wit_2_split_goal_1 : Always_positive_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(nia).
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
  destruct (Z.eq_dec a 0); [reflexivity |].
  destruct (Z_ge_lt_dec (b * b - 4 * a * c) 0); [reflexivity |].
  destruct (Z_gt_le_dec a 0); lia.
Qed.

Lemma proof_of_Always_positive_return_wit_1 : Always_positive_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_Always_positive_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_Always_positive_return_wit_2_split_goal_1 : Always_positive_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros.
  subst delta0 delta2.
  assert (Hprod : 0 <= (d - 1) * (a * c)) by nia.
  assert (Hdisc : b * b - 4 * a * c < 0) by nia.
  unfold Always_pos.
  destruct (Z.eq_dec a 0); [lia |].
  destruct (Z_ge_lt_dec (b * b - 4 * a * c) 0); [lia |].
  destruct (Z_gt_le_dec a 0); lia.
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
  destruct (Z.eq_dec a 0); [reflexivity |].
  destruct (Z_ge_lt_dec (b * b - 4 * a * c) 0); [reflexivity |].
  exfalso; nia.
Qed.

Lemma proof_of_Always_positive_return_wit_3 : Always_positive_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_Always_positive_return_wit_3_split_goal_1.
Qed.

Lemma proof_of_Always_positive_return_wit_4_split_goal_1 : Always_positive_return_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros.
  assert (Hd : d = 1) by lia.
  subst d delta0 delta2.
  assert (Hdisc : b * b - 4 * a * c >= 0) by nia.
  unfold Always_pos.
  destruct (Z.eq_dec a 0); [reflexivity |].
  destruct (Z_ge_lt_dec (b * b - 4 * a * c) 0); [reflexivity | lia].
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

