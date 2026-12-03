From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_LLM.simple_arith Require Import test_prime_goal.
From SimpleC.EE.QCP_demos_LLM.simple_arith Require Import test_prime_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.simple_arith.test_prime_lib.
Local Open Scope sac.

Lemma proof_of_test_prime_entail_wit_1_split_goal_1 : test_prime_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply no_factor_between_empty; lia.
Qed.

Lemma proof_of_test_prime_entail_wit_1 : test_prime_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_test_prime_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_test_prime_entail_wit_2_split_goal_1 : test_prime_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply no_factor_between_snoc; assumption.
Qed.

Lemma proof_of_test_prime_entail_wit_2 : test_prime_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_test_prime_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_test_prime_return_wit_1_split_goal_1 : test_prime_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (d = x) by lia.
  subst d.
  apply prime_of_no_factor_from_2; assumption.
Qed.

Lemma proof_of_test_prime_return_wit_1 : test_prime_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_test_prime_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_test_prime_return_wit_2_split_goal_1 : test_prime_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  apply (not_prime_of_mod_factor x d); [assumption | nia | assumption].
Qed.

Lemma proof_of_test_prime_return_wit_2 : test_prime_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_test_prime_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_test_prime_return_wit_3_split_goal_1 : test_prime_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  apply not_prime_lt_2; lia.
Qed.

Lemma proof_of_test_prime_return_wit_3 : test_prime_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_test_prime_return_wit_3_split_goal_1.
Qed.

Lemma proof_of_test_prime_sqrt_entail_wit_1_split_goal_1 : test_prime_sqrt_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply no_factor_between_empty; lia.
Qed.

Lemma proof_of_test_prime_sqrt_entail_wit_1 : test_prime_sqrt_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_test_prime_sqrt_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_test_prime_sqrt_entail_wit_2_split_goal_1 : test_prime_sqrt_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply no_factor_between_snoc; assumption.
Qed.

Lemma proof_of_test_prime_sqrt_entail_wit_2 : test_prime_sqrt_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_test_prime_sqrt_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_test_prime_sqrt_return_wit_1_split_goal_1 : test_prime_sqrt_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply (prime_of_no_factor_before_square x d); assumption || lia.
Qed.

Lemma proof_of_test_prime_sqrt_return_wit_1 : test_prime_sqrt_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_test_prime_sqrt_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_test_prime_sqrt_return_wit_2_split_goal_1 : test_prime_sqrt_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  apply (not_prime_of_mod_factor x d); [assumption | nia | assumption].
Qed.

Lemma proof_of_test_prime_sqrt_return_wit_2 : test_prime_sqrt_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_test_prime_sqrt_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_test_prime_sqrt_return_wit_3_split_goal_1 : test_prime_sqrt_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  apply not_prime_lt_2; lia.
Qed.

Lemma proof_of_test_prime_sqrt_return_wit_3 : test_prime_sqrt_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_test_prime_sqrt_return_wit_3_split_goal_1.
Qed.

