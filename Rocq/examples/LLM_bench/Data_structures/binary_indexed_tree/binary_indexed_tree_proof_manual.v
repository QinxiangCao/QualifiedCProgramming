From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree Require Import binary_indexed_tree_goal.
From SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree Require Import binary_indexed_tree_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_lib.
Local Open Scope sac.

Lemma proof_of_lowbit_return_wit_1_split_goal_1 : lowbit_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(reflexivity).
Qed.

Lemma proof_of_lowbit_return_wit_1 : lowbit_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_lowbit_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_add_safety_wit_1_split_goal_1 : add_safety_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  destruct PreH8 as [Ha [Hbit [Hzero Hnodes]]].
  apply FenwickAddProgress_unfold in PreH10.
  destruct PreH10 as [Hlen [Hslot [Hcovers Hprogress]]].
  rewrite (proj2 (Hprogress pos_2 ltac:(lia)) (or_intror (Z.le_refl pos_2))).
  rewrite Hnodes by lia.
  pose proof (proj1 (FenwickNodeSum_add_point__add_node_update
    a pos delta pos_2 ltac:(lia) ltac:(lia)) (Hcovers PreH1)) as Hsum.
  rewrite <- Hsum.
  unfold FenwickNodeSum.
  pose proof (FenwickNodeLo_bounds pos_2 ltac:(lia)).
  exact (proj2 (PreH9 (FenwickNodeLo pos_2) pos_2 ltac:(lia))).
Qed.

Lemma proof_of_add_safety_wit_1_split_goal_2 : add_safety_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  destruct PreH8 as [Ha [Hbit [Hzero Hnodes]]].
  apply FenwickAddProgress_unfold in PreH10.
  destruct PreH10 as [Hlen [Hslot [Hcovers Hprogress]]].
  rewrite (proj2 (Hprogress pos_2 ltac:(lia)) (or_intror (Z.le_refl pos_2))).
  rewrite Hnodes by lia.
  pose proof (proj1 (FenwickNodeSum_add_point__add_node_update
    a pos delta pos_2 ltac:(lia) ltac:(lia)) (Hcovers PreH1)) as Hsum.
  rewrite <- Hsum.
  unfold FenwickNodeSum.
  pose proof (FenwickNodeLo_bounds pos_2 ltac:(lia)).
  exact (proj1 (PreH9 (FenwickNodeLo pos_2) pos_2 ltac:(lia))).
Qed.

Lemma proof_of_add_safety_wit_1 : add_safety_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_add_safety_wit_1_split_goal_1.
  - Goal_apply proof_of_add_safety_wit_1_split_goal_2.
Qed.

Lemma proof_of_add_safety_wit_2_split_goal_1 : add_safety_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (Fenwick_add_index_increases pos_2 ltac:(lia)).
  lia.
Qed.

Lemma proof_of_add_safety_wit_2_split_goal_2 : add_safety_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (Fenwick_add_index_increases pos_2 ltac:(lia)).
  int_auto.
Qed.

Lemma proof_of_add_safety_wit_2 : add_safety_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_add_safety_wit_2_split_goal_1.
  - Goal_apply proof_of_add_safety_wit_2_split_goal_2.
Qed.

Lemma proof_of_add_entail_wit_1_split_goal_1 : add_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply FenwickAddProgress_unfold.
  split; [reflexivity |].
  split; [reflexivity |].
  split.
  - intros. apply FenwickCovers_self; lia.
  - intros node Hnode. split.
    + intros [Hcovers Hbefore]. unfold FenwickCovers in Hcovers. lia.
    + intros. reflexivity.
Qed.

Lemma proof_of_add_entail_wit_1 : add_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_add_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_add_entail_wit_2_split_goal_1 : add_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst retval.
  apply FenwickAddProgress_step__add_progress; [|lia|exact PreH11].
  unfold FenwickRep in PreH9. tauto.
Qed.

Lemma proof_of_add_entail_wit_2_split_goal_2 : add_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst retval.
  pose proof (Fenwick_add_index_increases pos_2 ltac:(lia)). lia.
Qed.

Lemma proof_of_add_entail_wit_2_split_goal_3 : add_entail_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst retval.
  pose proof (FenwickLowbit_positive pos_2 ltac:(lia)). lia.
Qed.

Lemma proof_of_add_entail_wit_2 : add_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_add_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_add_entail_wit_2_split_goal_2.
  - Goal_apply proof_of_add_entail_wit_2_split_goal_3.
Qed.

Lemma proof_of_add_return_wit_1_split_goal_1 : add_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH8 as [Ha [Hbit [Hzero Hnodes]]].
  apply FenwickAddProgress_unfold in PreH10.
  destruct PreH10 as [Hlen [Hslot [Hcovers Hprogress]]].
  unfold FenwickRep.
  split.
  - unfold FenwickAddArray. rewrite Zlength_replace_Znth. exact Ha.
  - split; [lia|]. split.
    + unfold FenwickAddArray. rewrite Znth_replace_Znth_Diff by lia. exact Hzero.
    + intros node Hnode.
      pose proof (FenwickNodeSum_add_point__add_node_update
        a pos delta node ltac:(lia) ltac:(lia)) as [Hupdated Hunchanged].
      assert (Hdec : FenwickCovers node pos \/ ~ FenwickCovers node pos).
      { unfold FenwickCovers.
        destruct (Z_le_dec (FenwickNodeLo node) pos);
          destruct (Z_le_dec pos node); [left; lia | right; lia | right; lia | right; lia]. }
      destruct Hdec as [Hcov|Hcov].
      * assert (Hpast : node < pos_2) by lia.
        rewrite (proj1 (Hprogress node Hnode) (conj Hcov Hpast)).
        rewrite Hnodes by lia. symmetry. apply Hupdated. exact Hcov.
      * rewrite (proj2 (Hprogress node Hnode) (or_introl Hcov)).
        rewrite Hnodes by lia. symmetry. apply Hunchanged. exact Hcov.
Qed.

Lemma proof_of_add_return_wit_1 : add_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_add_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_query_safety_wit_3_split_goal_1 : query_safety_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (Fenwick_query_step_int_safe__query_step a bit_l n pos pos_2 sum_2
    PreH9 PreH10 ltac:(lia) PreH5 PreH6 PreH11) as Hsafe.
  exact (proj2 Hsafe).
Qed.

Lemma proof_of_query_safety_wit_3_split_goal_2 : query_safety_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (Fenwick_query_step_int_safe__query_step a bit_l n pos pos_2 sum_2
    PreH9 PreH10 ltac:(lia) PreH5 PreH6 PreH11) as Hsafe.
  exact (proj1 Hsafe).
Qed.

Lemma proof_of_query_safety_wit_3 : query_safety_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_query_safety_wit_3_split_goal_1.
  - Goal_apply proof_of_query_safety_wit_3_split_goal_2.
Qed.

Lemma proof_of_query_safety_wit_4_split_goal_1 : query_safety_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (Fenwick_query_index_decreases pos_2 ltac:(lia)).
  lia.
Qed.

Lemma proof_of_query_safety_wit_4_split_goal_2 : query_safety_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (Fenwick_query_index_decreases pos_2 ltac:(lia)).
  int_auto.
Qed.

Lemma proof_of_query_safety_wit_4 : query_safety_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_query_safety_wit_4_split_goal_1.
  - Goal_apply proof_of_query_safety_wit_4_split_goal_2.
Qed.

Lemma proof_of_query_entail_wit_1_split_goal_1 : query_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_query_entail_wit_1 : query_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_query_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_query_entail_wit_2_split_goal_1 : query_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst retval.
  apply (FenwickQueryState_step a bit_l n pos pos_2 sum_2 PreH10 ltac:(lia) PreH12).
Qed.

Lemma proof_of_query_entail_wit_2_split_goal_2 : query_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (Fenwick_query_step_int_safe__query_step a bit_l n pos pos_2 sum_2
    PreH10 PreH11 ltac:(lia) PreH6 PreH7 PreH12) as Hsafe.
  exact (proj2 Hsafe).
Qed.

Lemma proof_of_query_entail_wit_2_split_goal_3 : query_entail_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (Fenwick_query_step_int_safe__query_step a bit_l n pos pos_2 sum_2
    PreH10 PreH11 ltac:(lia) PreH6 PreH7 PreH12) as Hsafe.
  exact (proj1 Hsafe).
Qed.

Lemma proof_of_query_entail_wit_2_split_goal_4 : query_entail_wit_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (Fenwick_query_index_decreases pos_2 ltac:(lia)).
  lia.
Qed.

Lemma proof_of_query_entail_wit_2_split_goal_5 : query_entail_wit_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (Fenwick_query_index_decreases pos_2 ltac:(lia)).
  lia.
Qed.

Lemma proof_of_query_entail_wit_2 : query_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_query_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_query_entail_wit_2_split_goal_2.
  - Goal_apply proof_of_query_entail_wit_2_split_goal_3.
  - Goal_apply proof_of_query_entail_wit_2_split_goal_4.
  - Goal_apply proof_of_query_entail_wit_2_split_goal_5.
Qed.

Lemma proof_of_query_return_wit_1_split_goal_1 : query_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (pos_2 = 0) by lia.
  subst pos_2.
  unfold FenwickQueryState in PreH11.
  rewrite FenwickPrefixSum_zero in PreH11.
  lia.
Qed.

Lemma proof_of_query_return_wit_1 : query_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_query_return_wit_1_split_goal_1.
Qed.

