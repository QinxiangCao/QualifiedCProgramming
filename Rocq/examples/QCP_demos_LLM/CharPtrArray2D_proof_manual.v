From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_LLM Require Import CharPtrArray2D_goal.
From SimpleC.EE.QCP_demos_LLM Require Import CharPtrArray2D_proof_auto.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_check_dict_case_safety_wit_39_split_goal_1 : check_dict_case_safety_wit_39_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (PreH18 k (conj PreH13 PreH14)) as [[Hpos Hbound] Hzero].
  try dump_pre_spatial.
  lia || int_auto.
Qed.

Lemma proof_of_check_dict_case_safety_wit_39_split_goal_2 : check_dict_case_safety_wit_39_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_check_dict_case_safety_wit_39 : check_dict_case_safety_wit_39.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_check_dict_case_safety_wit_39_split_goal_1.
  - Goal_apply proof_of_check_dict_case_safety_wit_39_split_goal_2.
Qed.

Lemma proof_of_check_dict_case_safety_wit_40_split_goal_1 : check_dict_case_safety_wit_40_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (PreH16 k (conj PreH11 PreH12)) as [[Hpos Hbound] Hzero].
  try dump_pre_spatial.
  lia || int_auto.
Qed.

Lemma proof_of_check_dict_case_safety_wit_40_split_goal_2 : check_dict_case_safety_wit_40_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_check_dict_case_safety_wit_40 : check_dict_case_safety_wit_40.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_check_dict_case_safety_wit_40_split_goal_1.
  - Goal_apply proof_of_check_dict_case_safety_wit_40_split_goal_2.
Qed.

Lemma proof_of_check_dict_case_entail_wit_2_split_goal_spatial : check_dict_case_entail_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite (Znth_indep rows k inhabitant nil) by lia.
  cancel.
Qed.

Lemma proof_of_check_dict_case_entail_wit_2 : check_dict_case_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_check_dict_case_entail_wit_2_split_goal_spatial.
Qed.

Lemma proof_of_check_dict_case_entail_wit_4_split_goal_1 : check_dict_case_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (PreH6 k (conj PreH1 PreH2)) as [[Hpos Hbound] Hzero].
  exact Hpos.
Qed.

Lemma proof_of_check_dict_case_entail_wit_4 : check_dict_case_entail_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_check_dict_case_entail_wit_4_split_goal_1.
Qed.

Lemma proof_of_check_dict_case_entail_wit_5_1_split_goal_1 : check_dict_case_entail_wit_5_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (PreH18 k (conj PreH13 PreH14)) as [[Hpos Hbound] Hzero].
  assert (Hneq : i <> Zlength (Znth k rows nil) - 1).
  { intro Heq. rewrite Heq in PreH10. contradiction. }
  lia.
Qed.

Lemma proof_of_check_dict_case_entail_wit_5_1 : check_dict_case_entail_wit_5_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_check_dict_case_entail_wit_5_1_split_goal_1.
Qed.

Lemma proof_of_check_dict_case_entail_wit_5_2_split_goal_1 : check_dict_case_entail_wit_5_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (PreH16 k (conj PreH11 PreH12)) as [[Hpos Hbound] Hzero].
  assert (Hneq : i <> Zlength (Znth k rows nil) - 1).
  { intro Heq. rewrite Heq in PreH8. contradiction. }
  lia.
Qed.

Lemma proof_of_check_dict_case_entail_wit_5_2 : check_dict_case_entail_wit_5_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_check_dict_case_entail_wit_5_2_split_goal_1.
Qed.

Lemma proof_of_check_dict_case_entail_wit_6_split_goal_spatial : check_dict_case_entail_wit_6_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (CharPtrArray2.missing_i_merge_to_full keys k dict_size row_ptr rows (Znth k rows nil) ltac:(lia)) as Hmerge.
  change (((keys + k * sizeof(PTR)) # Ptr |-> row_ptr) **
    CharArray.full row_ptr (Zlength (Znth k rows nil)) (Znth k rows nil) **
    CharPtrArray2.missing_i keys dict_size k row_ptr rows |--
    CharPtrArray2.full keys dict_size (replace_Znth k (Znth k rows nil) rows)) in Hmerge.
  sep_apply_l_atomic Hmerge.
  rewrite replace_Znth_Znth by lia.
  cancel.
Qed.

Lemma proof_of_check_dict_case_entail_wit_6 : check_dict_case_entail_wit_6.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_check_dict_case_entail_wit_6_split_goal_spatial.
Qed.

Lemma proof_of_check_dict_case_return_wit_2_split_goal_spatial : check_dict_case_return_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (CharPtrArray2.missing_i_merge_to_full
    keys k dict_size row_ptr rows (Znth k rows nil) ltac:(lia)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  change CharPtrArray2.ElemArray.full with CharArray.full in Hmerge.
  rewrite replace_Znth_Znth in Hmerge by lia.
  sep_apply_r_atomic Hmerge.
  cancel.
  cancel (CharArray.full row_ptr (Zlength (Znth k rows nil)) (Znth k rows nil)).
Qed.

Lemma proof_of_check_dict_case_return_wit_2 : check_dict_case_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_check_dict_case_return_wit_2_split_goal_spatial.
Qed.

Lemma proof_of_check_dict_case_return_wit_3_split_goal_spatial : check_dict_case_return_wit_3_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (CharPtrArray2.missing_i_merge_to_full
    keys k dict_size row_ptr rows (Znth k rows nil) ltac:(lia)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  change CharPtrArray2.ElemArray.full with CharArray.full in Hmerge.
  rewrite replace_Znth_Znth in Hmerge by lia.
  sep_apply_r_atomic Hmerge.
  cancel.
  cancel (CharArray.full row_ptr (Zlength (Znth k rows nil)) (Znth k rows nil)).
Qed.

Lemma proof_of_check_dict_case_return_wit_3 : check_dict_case_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_check_dict_case_return_wit_3_split_goal_spatial.
Qed.

Lemma proof_of_check_dict_case_return_wit_4_split_goal_spatial : check_dict_case_return_wit_4_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (CharPtrArray2.missing_i_merge_to_full
    keys k dict_size row_ptr rows (Znth k rows nil) ltac:(lia)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  change CharPtrArray2.ElemArray.full with CharArray.full in Hmerge.
  rewrite replace_Znth_Znth in Hmerge by lia.
  sep_apply_r_atomic Hmerge.
  cancel.
  cancel (CharArray.full row_ptr (Zlength (Znth k rows nil)) (Znth k rows nil)).
Qed.

Lemma proof_of_check_dict_case_return_wit_4 : check_dict_case_return_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_check_dict_case_return_wit_4_split_goal_spatial.
Qed.

Lemma proof_of_check_dict_case_return_wit_5_split_goal_spatial : check_dict_case_return_wit_5_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (CharPtrArray2.missing_i_merge_to_full
    keys k dict_size row_ptr rows (Znth k rows nil) ltac:(lia)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  change CharPtrArray2.ElemArray.full with CharArray.full in Hmerge.
  rewrite replace_Znth_Znth in Hmerge by lia.
  sep_apply_r_atomic Hmerge.
  cancel.
  cancel (CharArray.full row_ptr (Zlength (Znth k rows nil)) (Znth k rows nil)).
Qed.

Lemma proof_of_check_dict_case_return_wit_5 : check_dict_case_return_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_check_dict_case_return_wit_5_split_goal_spatial.
Qed.

Lemma proof_of_check_dict_case_return_wit_6_split_goal_spatial : check_dict_case_return_wit_6_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (CharPtrArray2.missing_i_merge_to_full
    keys k dict_size row_ptr rows (Znth k rows nil) ltac:(lia)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  change CharPtrArray2.ElemArray.full with CharArray.full in Hmerge.
  rewrite replace_Znth_Znth in Hmerge by lia.
  sep_apply_r_atomic Hmerge.
  cancel.
  cancel (CharArray.full row_ptr (Zlength (Znth k rows nil)) (Znth k rows nil)).
Qed.

Lemma proof_of_check_dict_case_return_wit_6 : check_dict_case_return_wit_6.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_check_dict_case_return_wit_6_split_goal_spatial.
Qed.

