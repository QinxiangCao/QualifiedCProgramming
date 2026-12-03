From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Engineering.string Require Import search_goal.
From SimpleC.EE.LLM_bench.Engineering.string Require Import search_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Local Open Scope sac.

Lemma proof_of_memchr_entail_wit_1_split_goal_1 : memchr_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_memchr_entail_wit_1 : memchr_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_memchr_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_memchr_entail_wit_2_split_goal_1 : memchr_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec k i) as [Heq | Hneq].
  - subst k. exact PreH1.
  - apply PreH11. lia.
Qed.

Lemma proof_of_memchr_entail_wit_2 : memchr_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_memchr_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_memchr_return_wit_1_split_goal_1 : memchr_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold memchr_result.
  right. split.
  - intros k Hk. apply PreH10. lia.
  - reflexivity.
Qed.

Lemma proof_of_memchr_return_wit_1 : memchr_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_memchr_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_memchr_return_wit_2_split_goal_1 : memchr_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold memchr_result.
  left. exists i.
  split; [lia |].
  split; [exact PreH1 |].
  split; [exact PreH11 |].
  rewrite sizeof_char. lia.
Qed.

Lemma proof_of_memchr_return_wit_2 : memchr_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_memchr_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_strchr_entail_wit_1_split_goal_1 : strchr_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
Qed.

Lemma proof_of_strchr_entail_wit_1_split_goal_2 : strchr_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  apply string_length_nonneg.
Qed.

Lemma proof_of_strchr_entail_wit_1 : strchr_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_strchr_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_strchr_entail_wit_1_split_goal_2.
Qed.

Lemma proof_of_strchr_entail_wit_2_split_goal_1 : strchr_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hi : i < string_length str).
  { eapply c_string_nonzero_index_lt; eauto. }
  rewrite c_string_Znth_inside in PreH1 by lia.
  destruct (Z.eq_dec k i) as [Heq | Hneq].
  - subst k. exact PreH1.
  - apply PreH9. lia.
Qed.

Lemma proof_of_strchr_entail_wit_2_split_goal_2 : strchr_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (c_string_nonzero_index_lt str i PreH7 PreH8 PreH2).
  lia.
Qed.

Lemma proof_of_strchr_entail_wit_2 : strchr_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_strchr_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_strchr_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_strchr_return_wit_1_split_goal_1 : strchr_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (c_string_zero_index_eq_length str i PreH3 PreH7 PreH8 PreH2) as Hi.
  unfold strchr_result.
  right. split.
  - rewrite <- Hi. exact PreH9.
  - right. split; [exact PreH1 | reflexivity].
Qed.

Lemma proof_of_strchr_return_wit_1 : strchr_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_strchr_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_strchr_return_wit_2_split_goal_1 : strchr_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (c_string_zero_index_eq_length str i PreH3 PreH7 PreH8 PreH2) as Hi.
  unfold strchr_result.
  right. split.
  - rewrite PreH1 in PreH9. rewrite <- Hi. exact PreH9.
  - left. split; [reflexivity | rewrite sizeof_char; lia].
Qed.

Lemma proof_of_strchr_return_wit_2 : strchr_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_strchr_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_strchr_return_wit_3_split_goal_1 : strchr_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (c_string_nonzero_index_lt str i PreH7 PreH8 PreH2) as Hi.
  rewrite c_string_Znth_inside in PreH1 by lia.
  unfold strchr_result.
  left. exists i.
  split; [lia |].
  split; [exact PreH1 |].
  split; [exact PreH9 | rewrite sizeof_char; lia].
Qed.

Lemma proof_of_strchr_return_wit_3 : strchr_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_strchr_return_wit_3_split_goal_1.
Qed.

