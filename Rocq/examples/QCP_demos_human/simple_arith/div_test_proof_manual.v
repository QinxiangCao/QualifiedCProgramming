From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_human.simple_arith Require Import div_test_c_program.
#[local] Existing Instance div_test_c_program.ProgramCEnv | 0.
From SimpleC.EE.QCP_demos_human.simple_arith Require Import div_test_goal.
From SimpleC.EE.QCP_demos_human.simple_arith Require Import div_test_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.simple_arith.PDiv_lib.
Local Open Scope sac.

Lemma proof_of_div_test_return_wit_1_split_goal_1 : div_test_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold Pos_Div.
  destruct (Z.eq_dec c 0); [contradiction |].
  destruct (Z_lt_ge_dec ((a * b) ÷ c) 0); [lia | reflexivity].
Qed.

Lemma proof_of_div_test_return_wit_1 : div_test_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_div_test_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_div_test_return_wit_2_split_goal_1 : div_test_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold Pos_Div.
  destruct (Z.eq_dec c 0); [reflexivity |].
  destruct (Z_lt_ge_dec ((a * b) ÷ c) 0); [reflexivity | lia].
Qed.

Lemma proof_of_div_test_return_wit_2 : div_test_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_div_test_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_div_test_return_wit_3_split_goal_1 : div_test_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_div_test_return_wit_3 : div_test_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_div_test_return_wit_3_split_goal_1.
Qed.

