From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_tutorial Require Import branch_join_private_condition_goal.
From SimpleC.EE.QCP_demos_tutorial Require Import branch_join_private_condition_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_tutorial.branch_join_private_condition_lib.
Local Open Scope sac.

Lemma proof_of_f_entail_wit_1_1_split_goal_1 : f_entail_wit_1_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold step.
  rewrite Z.rem_mod_nonneg in PreH1 by lia.
  rewrite Zmod_even in PreH1.
  destruct (Z.even x).
  - apply Z.quot_div_nonneg; lia.
  - discriminate.
Qed.

Lemma proof_of_f_entail_wit_1_1 : f_entail_wit_1_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_f_entail_wit_1_1_split_goal_1.
Qed.

Lemma proof_of_f_entail_wit_1_2_split_goal_1 : f_entail_wit_1_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold step.
  rewrite Z.rem_mod_nonneg in PreH1 by lia.
  rewrite Zmod_even in PreH1.
  destruct (Z.even x).
  - exfalso. apply PreH1. reflexivity.
  - reflexivity.
Qed.

Lemma proof_of_f_entail_wit_1_2 : f_entail_wit_1_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_f_entail_wit_1_2_split_goal_1.
Qed.

