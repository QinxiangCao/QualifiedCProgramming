From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_human Require Import chars_c_program.
#[local] Existing Instance chars_c_program.ProgramCEnv | 0.
From SimpleC.EE.QCP_demos_human Require Import chars_goal.
From SimpleC.EE.QCP_demos_human Require Import chars_proof_auto.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_chars_initialize_entail_wit_1_split_goal_1 : chars_initialize_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_chars_initialize_entail_wit_1 : chars_initialize_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_chars_initialize_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_chars_initialize_entail_wit_2_split_goal_1 : chars_initialize_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold repeat_Z.
  replace (i + 1) with (Z.succ i) by lia.
  rewrite Z2Nat.inj_succ by lia.
  generalize (Z.to_nat i).
  intro k; induction k as [| k IH].
  - reflexivity.
  - simpl; f_equal; exact IH.
Qed.

Lemma proof_of_chars_initialize_entail_wit_2 : chars_initialize_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_chars_initialize_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_chars_initialize_return_wit_1_split_goal_spatial : chars_initialize_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = n) by lia.
  subst i.
  cancel.
Qed.

Lemma proof_of_chars_initialize_return_wit_1 : chars_initialize_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_chars_initialize_return_wit_1_split_goal_spatial.
Qed.

