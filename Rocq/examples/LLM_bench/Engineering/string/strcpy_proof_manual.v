From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Engineering.string Require Import strcpy_goal.
From SimpleC.EE.LLM_bench.Engineering.string Require Import strcpy_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Local Open Scope sac.

Lemma proof_of_strcpy_entail_wit_1_split_goal_1 : strcpy_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold string_length.
  apply Zlength_nonneg.
Qed.

Lemma proof_of_strcpy_entail_wit_1_split_goal_2 : strcpy_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).

Qed.

Lemma proof_of_strcpy_entail_wit_1 : strcpy_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_strcpy_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_strcpy_entail_wit_1_split_goal_2.
Qed.

Lemma proof_of_strcpy_entail_wit_2_split_goal_1 : strcpy_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (strncpy_c_string_nonzero_lt src_str i ltac:(assumption) ltac:(lia) ltac:(lia)).
  lia.
Qed.

Lemma proof_of_strcpy_entail_wit_2_split_goal_2 : strcpy_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply strncpy_sublist_succ; assumption.
Qed.

Lemma proof_of_strcpy_entail_wit_2 : strcpy_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_strcpy_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_strcpy_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_strcpy_return_wit_1_split_goal_spatial : strcpy_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (strncpy_c_string_zero_ge_length src_str i PreH2 PreH1 PreH4 PreH5) as Hlen.
  assert (i = string_length src_str) by lia.
  subst i.
  rewrite sublist_self by (unfold string_length; lia).
  unfold c_string.
  rewrite CharArray.undef_seg_empty.
  cancel (CharArray.full dest (string_length src_str + 1) (src_str ++ 0 :: nil)).
  cancel emp.
Qed.

Lemma proof_of_strcpy_return_wit_1 : strcpy_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_strcpy_return_wit_1_split_goal_spatial.
Qed.

Lemma proof_of_strncpy_entail_wit_1_split_goal_1 : strncpy_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold string_length.
  apply Zlength_nonneg.
Qed.

Lemma proof_of_strncpy_entail_wit_1_split_goal_2 : strncpy_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).

Qed.

Lemma proof_of_strncpy_entail_wit_1 : strncpy_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_strncpy_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_strncpy_entail_wit_1_split_goal_2.
Qed.

Lemma proof_of_strncpy_entail_wit_2_split_goal_1 : strncpy_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (strncpy_c_string_nonzero_lt src_str i ltac:(assumption) ltac:(lia) ltac:(lia)).
  lia.
Qed.

Lemma proof_of_strncpy_entail_wit_2_split_goal_2 : strncpy_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply strncpy_sublist_succ; assumption.
Qed.

Lemma proof_of_strncpy_entail_wit_2 : strncpy_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_strncpy_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_strncpy_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_strncpy_entail_wit_3_1_split_goal_1 : strncpy_entail_wit_3_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold strncpy_content.
  split; [lia |].
  left. split; [lia | reflexivity].
Qed.

Lemma proof_of_strncpy_entail_wit_3_1 : strncpy_entail_wit_3_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_strncpy_entail_wit_3_1_split_goal_1.
Qed.

Lemma proof_of_strncpy_entail_wit_3_2_split_goal_1 : strncpy_entail_wit_3_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros.
  eapply strncpy_c_string_zero_ge_length; eauto.
Qed.

Lemma proof_of_strncpy_entail_wit_3_2_split_goal_2 : strncpy_entail_wit_3_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold strncpy_content.
  split; [lia |].
  left. split; [lia | reflexivity].
Qed.

Lemma proof_of_strncpy_entail_wit_3_2 : strncpy_entail_wit_3_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_strncpy_entail_wit_3_2_split_goal_1.
  - Goal_apply proof_of_strncpy_entail_wit_3_2_split_goal_2.
Qed.

Lemma proof_of_strncpy_entail_wit_4_split_goal_1 : strncpy_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply strncpy_content_pad_zero_step; auto.
Qed.

Lemma proof_of_strncpy_entail_wit_4 : strncpy_entail_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_strncpy_entail_wit_4_split_goal_1.
Qed.

Lemma proof_of_strncpy_return_wit_1 : strncpy_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = n) by lia.
  subst i.
  Exists out.
  rewrite CharArray.undef_seg_empty.
  split_pure_spatial.
  - cancel (CharArray.full dest n out).
    cancel (store_string src src_str).
  - split_pures; dump_pre_spatial; auto.
Qed.

