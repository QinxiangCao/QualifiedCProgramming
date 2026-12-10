From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_LLM Require Import IntArray2D_goal.
From SimpleC.EE.QCP_demos_LLM Require Import IntArray2D_proof_auto.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_max_fill_array2_safety_wit_7_split_goal_1 : max_fill_array2_safety_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH12 i j ltac:(lia)) as Hcell.
  dump_pre_spatial.
  int_auto.
Qed.

Lemma proof_of_max_fill_array2_safety_wit_7_split_goal_2 : max_fill_array2_safety_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH12 i j ltac:(lia)) as Hcell.
  dump_pre_spatial.
  int_auto.
Qed.

Lemma proof_of_max_fill_array2_safety_wit_7 : max_fill_array2_safety_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_max_fill_array2_safety_wit_7_split_goal_1.
  - Goal_apply proof_of_max_fill_array2_safety_wit_7_split_goal_2.
Qed.

Lemma proof_of_max_fill_array2_safety_wit_10_split_goal_1 : max_fill_array2_safety_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hquot : 0 <= Z.quot (sum - 1) capacity <= sum - 1).
  { split; [apply Z.quot_pos; lia | apply Z.quot_le_upper_bound; nia]. }
  nia.
Qed.

Lemma proof_of_max_fill_array2_safety_wit_10_split_goal_2 : max_fill_array2_safety_wit_10_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hquot : 0 <= Z.quot (sum - 1) capacity <= sum - 1).
  { split; [apply Z.quot_pos; lia | apply Z.quot_le_upper_bound; nia]. }
  nia.
Qed.

Lemma proof_of_max_fill_array2_safety_wit_10 : max_fill_array2_safety_wit_10.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_max_fill_array2_safety_wit_10_split_goal_1.
  - Goal_apply proof_of_max_fill_array2_safety_wit_10_split_goal_2.
Qed.

Lemma proof_of_max_fill_array2_safety_wit_11_split_goal_1 : max_fill_array2_safety_wit_11_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hquot : 0 <= Z.quot (sum - 1) capacity <= sum - 1).
  { split; [apply Z.quot_pos; lia | apply Z.quot_le_upper_bound; nia]. }
  nia.
Qed.

Lemma proof_of_max_fill_array2_safety_wit_11_split_goal_2 : max_fill_array2_safety_wit_11_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hquot : 0 <= Z.quot (sum - 1) capacity <= sum - 1).
  { split; [apply Z.quot_pos; lia | apply Z.quot_le_upper_bound; nia]. }
  nia.
Qed.

Lemma proof_of_max_fill_array2_safety_wit_11 : max_fill_array2_safety_wit_11.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_max_fill_array2_safety_wit_11_split_goal_1.
  - Goal_apply proof_of_max_fill_array2_safety_wit_11_split_goal_2.
Qed.

Lemma proof_of_max_fill_array2_entail_wit_2_split_goal_1 : max_fill_array2_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite (Znth_indep rows i nil inhabitant) by lia.
  apply PreH11; lia.
Qed.

Lemma proof_of_max_fill_array2_entail_wit_2 : max_fill_array2_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_max_fill_array2_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_max_fill_array2_entail_wit_3_split_goal_1 : max_fill_array2_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH14 i j ltac:(lia)) as Hcell.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_max_fill_array2_entail_wit_3_split_goal_2 : max_fill_array2_entail_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH14 i j ltac:(lia)) as Hcell.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_max_fill_array2_entail_wit_3_split_goal_spatial : max_fill_array2_entail_wit_3_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (grid + (i * grid_cols + j) * sizeof(INT)) with
    ((grid + i * grid_cols * sizeof(INT)) + j * sizeof(INT)) by ring.
  sep_apply (IntArray.missing_i_merge_to_full
    (grid + i * grid_cols * sizeof(INT)) j grid_cols
    (Znth j (Znth i rows inhabitant) 0) (Znth i rows inhabitant) ltac:(lia)).
  rewrite replace_Znth_Znth by lia.
  change (IntArray2.ElemArray.full (IntArray2.row_addr grid grid_cols i) grid_cols
    (Znth i rows inhabitant) ** IntArray2.missing_i grid i 0 grid_rows grid_cols rows
    |-- IntArray2.full grid grid_rows grid_cols rows).
  sep_apply (IntArray2.missing_i_merge_to_full grid i grid_rows grid_cols
    rows (Znth i rows inhabitant) ltac:(lia)).
  rewrite replace_Znth_Znth by lia.
  cancel.
Qed.

Lemma proof_of_max_fill_array2_entail_wit_3 : max_fill_array2_entail_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_max_fill_array2_entail_wit_3_split_goal_spatial.
  - Goal_apply proof_of_max_fill_array2_entail_wit_3_split_goal_1.
  - Goal_apply proof_of_max_fill_array2_entail_wit_3_split_goal_2.
Qed.

Lemma proof_of_max_fill_array2_entail_wit_4_1_split_goal_1 : max_fill_array2_entail_wit_4_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hquot : 0 <= Z.quot (sum - 1) capacity <= sum - 1).
  { split; [apply Z.quot_pos; lia | apply Z.quot_le_upper_bound; nia]. }
  nia.
Qed.

Lemma proof_of_max_fill_array2_entail_wit_4_1_split_goal_2 : max_fill_array2_entail_wit_4_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hquot : 0 <= Z.quot (sum - 1) capacity <= sum - 1).
  { split; [apply Z.quot_pos; lia | apply Z.quot_le_upper_bound; nia]. }
  nia.
Qed.

Lemma proof_of_max_fill_array2_entail_wit_4_1 : max_fill_array2_entail_wit_4_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_max_fill_array2_entail_wit_4_1_split_goal_1.
  - Goal_apply proof_of_max_fill_array2_entail_wit_4_1_split_goal_2.
Qed.

Lemma proof_of_max_fill_array2_entail_wit_4_2_split_goal_1 : max_fill_array2_entail_wit_4_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(nia || int_auto).
Qed.

Lemma proof_of_max_fill_array2_entail_wit_4_2 : max_fill_array2_entail_wit_4_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_max_fill_array2_entail_wit_4_2_split_goal_1.
Qed.

