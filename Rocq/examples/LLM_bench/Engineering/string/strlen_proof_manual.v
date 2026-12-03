From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Engineering.string Require Import strlen_goal.
From SimpleC.EE.LLM_bench.Engineering.string Require Import strlen_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Local Open Scope sac.

Lemma proof_of_strlen_entail_wit_1_split_goal_1 : strlen_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_strlen_entail_wit_1_split_goal_2 : strlen_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply string_length_nonneg.
Qed.

Lemma proof_of_strlen_entail_wit_1 : strlen_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_strlen_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_strlen_entail_wit_1_split_goal_2.
Qed.

Lemma proof_of_strlen_entail_wit_2_split_goal_1 : strlen_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi_lt : i < string_length str).
  { eapply c_string_nonzero_index_lt; eauto. }
  destruct (Z.eq_dec k i) as [Heq | Hneq].
  - subst k.
    rewrite c_string_Znth_inside in PreH1 by lia.
    exact PreH1.
  - apply PreH6; lia.
Qed.

Lemma proof_of_strlen_entail_wit_2_split_goal_2 : strlen_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi_lt : i < string_length str).
  { eapply c_string_nonzero_index_lt; eauto. }
  lia.
Qed.

Lemma proof_of_strlen_entail_wit_2 : strlen_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_strlen_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_strlen_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_strlen_return_wit_1_split_goal_1 : strlen_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply c_string_zero_index_eq_length; eauto.
Qed.

Lemma proof_of_strlen_return_wit_1 : strlen_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_strlen_return_wit_1_split_goal_1.
Qed.

