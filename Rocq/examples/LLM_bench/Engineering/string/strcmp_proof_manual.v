From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Engineering.string Require Import strcmp_goal.
From SimpleC.EE.LLM_bench.Engineering.string Require Import strcmp_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Local Open Scope sac.

Lemma proof_of_strcmp_safety_wit_4_split_goal_1 : strcmp_safety_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (c_string_char_bound str1 i ltac:(assumption) ltac:(lia)) as Hb1.
  pose proof (c_string_char_bound str2 i ltac:(assumption) ltac:(lia)) as Hb2.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_strcmp_safety_wit_4_split_goal_2 : strcmp_safety_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (c_string_char_bound str1 i ltac:(assumption) ltac:(lia)) as Hb1.
  pose proof (c_string_char_bound str2 i ltac:(assumption) ltac:(lia)) as Hb2.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_strcmp_safety_wit_4 : strcmp_safety_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_strcmp_safety_wit_4_split_goal_1.
  - Goal_apply proof_of_strcmp_safety_wit_4_split_goal_2.
Qed.

Lemma proof_of_strcmp_safety_wit_5_split_goal_1 : strcmp_safety_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (c_string_char_bound str1 i ltac:(assumption) ltac:(lia)) as Hb1.
  pose proof (c_string_char_bound str2 i ltac:(assumption) ltac:(lia)) as Hb2.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_strcmp_safety_wit_5_split_goal_2 : strcmp_safety_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (c_string_char_bound str1 i ltac:(assumption) ltac:(lia)) as Hb1.
  pose proof (c_string_char_bound str2 i ltac:(assumption) ltac:(lia)) as Hb2.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_strcmp_safety_wit_5 : strcmp_safety_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_strcmp_safety_wit_5_split_goal_1.
  - Goal_apply proof_of_strcmp_safety_wit_5_split_goal_2.
Qed.

Lemma proof_of_strcmp_entail_wit_1_split_goal_1 : strcmp_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_strcmp_entail_wit_1_split_goal_2 : strcmp_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold string_length. apply Zlength_nonneg.
Qed.

Lemma proof_of_strcmp_entail_wit_1_split_goal_3 : strcmp_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold string_length. apply Zlength_nonneg.
Qed.

Lemma proof_of_strcmp_entail_wit_1 : strcmp_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_strcmp_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_strcmp_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_strcmp_entail_wit_1_split_goal_3.
Qed.

Lemma proof_of_strcmp_entail_wit_2_split_goal_1 : strcmp_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply prefix_eq_extend; eauto.
Qed.

Lemma proof_of_strcmp_entail_wit_2_split_goal_2 : strcmp_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (c_string_nonzero_lt_length str2 i ltac:(assumption) ltac:(lia) ltac:(congruence)) as Hlt.
  lia.
Qed.

Lemma proof_of_strcmp_entail_wit_2_split_goal_3 : strcmp_entail_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (c_string_nonzero_lt_length str1 i ltac:(assumption) ltac:(lia) ltac:(congruence)) as Hlt.
  lia.
Qed.

Lemma proof_of_strcmp_entail_wit_2 : strcmp_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_strcmp_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_strcmp_entail_wit_2_split_goal_2.
  - Goal_apply proof_of_strcmp_entail_wit_2_split_goal_3.
Qed.

Lemma proof_of_strcmp_return_wit_1_split_goal_1 : strcmp_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold strcmp_result.
  exists i.
  repeat split; auto; try lia.
Qed.

Lemma proof_of_strcmp_return_wit_1 : strcmp_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_strcmp_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_strcmp_return_wit_2_split_goal_1 : strcmp_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold strcmp_result.
  exists i.
  repeat split; auto; try lia.
Qed.

Lemma proof_of_strcmp_return_wit_2 : strcmp_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_strcmp_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_strncmp_safety_wit_8_split_goal_1 : strncmp_safety_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (c_string_char_bound str1 i ltac:(assumption) ltac:(lia)) as Hb1.
  pose proof (c_string_char_bound str2 i ltac:(assumption) ltac:(lia)) as Hb2.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_strncmp_safety_wit_8_split_goal_2 : strncmp_safety_wit_8_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (c_string_char_bound str1 i ltac:(assumption) ltac:(lia)) as Hb1.
  pose proof (c_string_char_bound str2 i ltac:(assumption) ltac:(lia)) as Hb2.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_strncmp_safety_wit_8 : strncmp_safety_wit_8.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_strncmp_safety_wit_8_split_goal_1.
  - Goal_apply proof_of_strncmp_safety_wit_8_split_goal_2.
Qed.

Lemma proof_of_strncmp_safety_wit_9_split_goal_1 : strncmp_safety_wit_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (c_string_char_bound str1 i ltac:(assumption) ltac:(lia)) as Hb1.
  pose proof (c_string_char_bound str2 i ltac:(assumption) ltac:(lia)) as Hb2.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_strncmp_safety_wit_9_split_goal_2 : strncmp_safety_wit_9_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (c_string_char_bound str1 i ltac:(assumption) ltac:(lia)) as Hb1.
  pose proof (c_string_char_bound str2 i ltac:(assumption) ltac:(lia)) as Hb2.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_strncmp_safety_wit_9 : strncmp_safety_wit_9.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_strncmp_safety_wit_9_split_goal_1.
  - Goal_apply proof_of_strncmp_safety_wit_9_split_goal_2.
Qed.

Lemma proof_of_strncmp_entail_wit_1_split_goal_1 : strncmp_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_strncmp_entail_wit_1_split_goal_2 : strncmp_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold string_length. apply Zlength_nonneg.
Qed.

Lemma proof_of_strncmp_entail_wit_1_split_goal_3 : strncmp_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold string_length. apply Zlength_nonneg.
Qed.

Lemma proof_of_strncmp_entail_wit_1 : strncmp_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_strncmp_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_strncmp_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_strncmp_entail_wit_1_split_goal_3.
Qed.

Lemma proof_of_strncmp_entail_wit_2_split_goal_1 : strncmp_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply prefix_eq_extend; eauto.
Qed.

Lemma proof_of_strncmp_entail_wit_2_split_goal_2 : strncmp_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (c_string_nonzero_lt_length str2 i ltac:(assumption) ltac:(lia) ltac:(congruence)) as Hlt.
  lia.
Qed.

Lemma proof_of_strncmp_entail_wit_2_split_goal_3 : strncmp_entail_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (c_string_nonzero_lt_length str1 i ltac:(assumption) ltac:(lia) ltac:(congruence)) as Hlt.
  lia.
Qed.

Lemma proof_of_strncmp_entail_wit_2 : strncmp_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_strncmp_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_strncmp_entail_wit_2_split_goal_2.
  - Goal_apply proof_of_strncmp_entail_wit_2_split_goal_3.
Qed.

Lemma proof_of_strncmp_return_wit_1_split_goal_1 : strncmp_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold strncmp_result.
  exists i.
  repeat split; auto; try lia.

Qed.

Lemma proof_of_strncmp_return_wit_1 : strncmp_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_strncmp_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_strncmp_return_wit_2_split_goal_1 : strncmp_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold strncmp_result.
  exists i.
  repeat split; auto; try lia.

Qed.

Lemma proof_of_strncmp_return_wit_2 : strncmp_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_strncmp_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_strncmp_return_wit_3_split_goal_1 : strncmp_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold strncmp_result.
  exists i.
  repeat split; auto; try lia.
Qed.

Lemma proof_of_strncmp_return_wit_3 : strncmp_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_strncmp_return_wit_3_split_goal_1.
Qed.

