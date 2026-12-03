From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_LLM Require Import poly_sll_goal.
From SimpleC.EE.QCP_demos_LLM Require Import poly_sll_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.poly_sll_lib.
Local Open Scope sac.

Lemma proof_of_reverse_entail_wit_2_split_goal_1 : reverse_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(reflexivity).
Qed.

Lemma proof_of_reverse_entail_wit_2 : reverse_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_reverse_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_reverse_entail_wit_4_split_goal_1 : reverse_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst. simpl. rewrite <- app_assoc. reflexivity.
Qed.

Lemma proof_of_reverse_entail_wit_4 : reverse_entail_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_reverse_entail_wit_4_split_goal_1.
Qed.

Lemma proof_of_reverse_return_wit_1_split_goal_1 : reverse_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (sll_zero A storeA v l2 ltac:(unfold NULL; lia)).
  Intros_p Hnil.
  rewrite Hnil, app_nil_r in PreH1.
  dump_pre_spatial.
  rewrite PreH1, rev_involutive.
  reflexivity.
Qed.

Lemma proof_of_reverse_return_wit_1_split_goal_spatial : reverse_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (sll_zero A storeA v l2 ltac:(unfold NULL; lia)).
  Intros_p Hnil.
  cancel.
Qed.

Lemma proof_of_reverse_return_wit_1 : reverse_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_reverse_return_wit_1_split_goal_spatial.
  - Goal_apply proof_of_reverse_return_wit_1_split_goal_1.
Qed.

