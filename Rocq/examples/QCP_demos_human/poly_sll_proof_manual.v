From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_human Require Import poly_sll_c_program.
#[local] Existing Instance poly_sll_c_program.ProgramCEnv | 0.
From SimpleC.EE.QCP_demos_human Require Import poly_sll_goal.
From SimpleC.EE.QCP_demos_human Require Import poly_sll_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.poly_sll_lib.
Local Open Scope sac.

Lemma proof_of_reverse_entail_wit_1_split_goal_1 : reverse_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_reverse_entail_wit_1 : reverse_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_reverse_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_reverse_entail_wit_2_split_goal_1 : reverse_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst l2 l.
  simpl.
  rewrite <- app_assoc.
  reflexivity.
Qed.

Lemma proof_of_reverse_entail_wit_2 : reverse_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_reverse_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_reverse_return_wit_1_split_goal_1 : reverse_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (sll_zero A storeA v l2 PreH2).
  Intros_p Hnil.
  dump_pre_spatial.
  subst l2.
  rewrite app_nil_r in PreH1.
  rewrite PreH1, rev_involutive.
  reflexivity.
Qed.

Lemma proof_of_reverse_return_wit_1_split_goal_spatial : reverse_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (sll_zero A storeA v l2 PreH2).
  Intros_p Hnil.
  cancel.
Qed.

Lemma proof_of_reverse_return_wit_1 : reverse_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_reverse_return_wit_1_split_goal_spatial.
  - Goal_apply proof_of_reverse_return_wit_1_split_goal_1.
Qed.

