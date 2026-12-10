From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_LLM Require Import IntPtrArray2D_goal.
From SimpleC.EE.QCP_demos_LLM Require Import IntPtrArray2D_proof_auto.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_max_fill_safety_wit_7_split_goal_1 : max_fill_safety_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite (Znth_indep rows i nil inhabitant) by lia.
  specialize (PreH18 i j ltac:(lia)).
  int_auto.
Qed.

Lemma proof_of_max_fill_safety_wit_7_split_goal_2 : max_fill_safety_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite (Znth_indep rows i nil inhabitant) by lia.
  specialize (PreH18 i j ltac:(lia)).
  int_auto.
Qed.

Lemma proof_of_max_fill_safety_wit_7 : max_fill_safety_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_max_fill_safety_wit_7_split_goal_1.
  - Goal_apply proof_of_max_fill_safety_wit_7_split_goal_2.
Qed.

Lemma proof_of_max_fill_safety_wit_9_split_goal_1 : max_fill_safety_wit_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Z.quot_div_nonneg by lia.
  assert (Hq : (sum - 1) / capacity <= sum - 1).
  { apply Z.div_le_upper_bound; nia. }
  nia.
Qed.

Lemma proof_of_max_fill_safety_wit_9_split_goal_2 : max_fill_safety_wit_9_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Z.quot_div_nonneg by lia.
  assert (Hq : 0 <= (sum - 1) / capacity).
  { apply Z.div_pos; lia. }
  nia.
Qed.

Lemma proof_of_max_fill_safety_wit_9 : max_fill_safety_wit_9.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_max_fill_safety_wit_9_split_goal_1.
  - Goal_apply proof_of_max_fill_safety_wit_9_split_goal_2.
Qed.

Lemma proof_of_max_fill_safety_wit_10_split_goal_1 : max_fill_safety_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Z.quot_div_nonneg by lia.
  assert (Hq : (sum - 1) / capacity <= sum - 1).
  { apply Z.div_le_upper_bound; nia. }
  nia.
Qed.

Lemma proof_of_max_fill_safety_wit_10_split_goal_2 : max_fill_safety_wit_10_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Z.quot_div_nonneg by lia.
  assert (Hq : 0 <= (sum - 1) / capacity).
  { apply Z.div_pos; lia. }
  nia.
Qed.

Lemma proof_of_max_fill_safety_wit_10 : max_fill_safety_wit_10.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_max_fill_safety_wit_10_split_goal_1.
  - Goal_apply proof_of_max_fill_safety_wit_10_split_goal_2.
Qed.

Lemma proof_of_max_fill_entail_wit_2_split_goal_1 : max_fill_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite (Znth_indep rows i nil inhabitant) by lia.
  apply PreH11. lia.
Qed.

Lemma proof_of_max_fill_entail_wit_2_split_goal_spatial : max_fill_entail_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite (Znth_indep rows i inhabitant nil) by lia.
  cancel.
Qed.

Lemma proof_of_max_fill_entail_wit_2 : max_fill_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_max_fill_entail_wit_2_split_goal_spatial.
  - Goal_apply proof_of_max_fill_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_max_fill_entail_wit_4_split_goal_1 : max_fill_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite (Znth_indep rows i nil inhabitant) by lia.
  specialize (PreH18 i j ltac:(lia)).
  lia.
Qed.

Lemma proof_of_max_fill_entail_wit_4_split_goal_2 : max_fill_entail_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite (Znth_indep rows i nil inhabitant) by lia.
  specialize (PreH18 i j ltac:(lia)).
  lia.
Qed.

Lemma proof_of_max_fill_entail_wit_4_split_goal_3 : max_fill_entail_wit_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite (Znth_indep rows i nil inhabitant) by lia.
  specialize (PreH18 i j ltac:(lia)).
  lia.
Qed.

Lemma proof_of_max_fill_entail_wit_4_split_goal_4 : max_fill_entail_wit_4_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite (Znth_indep rows i nil inhabitant) by lia.
  specialize (PreH18 i j ltac:(lia)).
  lia.
Qed.

Lemma proof_of_max_fill_entail_wit_4 : max_fill_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_max_fill_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_max_fill_entail_wit_4_split_goal_2.
  - Goal_apply proof_of_max_fill_entail_wit_4_split_goal_3.
  - Goal_apply proof_of_max_fill_entail_wit_4_split_goal_4.
Qed.

Lemma proof_of_max_fill_entail_wit_5_split_goal_spatial : max_fill_entail_wit_5_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (IntPtrArray2.missing_i_merge_to_full grid i grid_rows row_ptr rows
    (Znth i rows nil) ltac:(lia)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  change IntPtrArray2.ElemArray.full with IntArray.full in Hmerge.
  sep_apply Hmerge.
  rewrite replace_Znth_Znth by lia.
  cancel.
Qed.

Lemma proof_of_max_fill_entail_wit_5 : max_fill_entail_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_max_fill_entail_wit_5_split_goal_spatial.
Qed.

Lemma proof_of_max_fill_entail_wit_6_1_split_goal_1 : max_fill_entail_wit_6_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.quot_div_nonneg by lia.
  assert (Hq : (sum - 1) / capacity <= sum - 1).
  { apply Z.div_le_upper_bound; nia. }
  nia.
Qed.

Lemma proof_of_max_fill_entail_wit_6_1_split_goal_2 : max_fill_entail_wit_6_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.quot_div_nonneg by lia.
  assert (Hq : 0 <= (sum - 1) / capacity).
  { apply Z.div_pos; lia. }
  nia.
Qed.

Lemma proof_of_max_fill_entail_wit_6_1 : max_fill_entail_wit_6_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_max_fill_entail_wit_6_1_split_goal_1.
  - Goal_apply proof_of_max_fill_entail_wit_6_1_split_goal_2.
Qed.

Lemma proof_of_max_fill_entail_wit_6_2_split_goal_1 : max_fill_entail_wit_6_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_max_fill_entail_wit_6_2 : max_fill_entail_wit_6_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_max_fill_entail_wit_6_2_split_goal_1.
Qed.

