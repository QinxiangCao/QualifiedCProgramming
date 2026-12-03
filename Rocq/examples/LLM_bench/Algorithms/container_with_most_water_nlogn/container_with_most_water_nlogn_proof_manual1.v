From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Algorithms.container_with_most_water_nlogn Require Import container_with_most_water_nlogn_goal.
Require Import AUXLib.MonotonicList.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.container_with_most_water_nlogn.container_with_most_water_nlogn_lib.
Local Open Scope sac.
Local Opaque IntArray.undef_full IntArray.undef_seg IntArray.full IntArray.seg.

Ltac nlogn_input_bounds :=
  match goal with Hlo : Forall (Z.le 0) ?l, Hhi : Forall (Z.ge 10000) ?l,
    Hlen : Zlength ?l = ?n |- _ =>
    assert (InputBounds : forall p, 0 <= p < n -> 0 <= Znth p l 0 <= 10000) by
      (intros p Hp;
       pose proof (proj1 (Forall_Znth _ 0 l) Hlo p ltac:(lia));
       pose proof (proj1 (Forall_Znth _ 0 l) Hhi p ltac:(lia)); lia)
  end.
Ltac nlogn_branch tac :=
  lazymatch goal with
  | |- _ |-- _ || _ =>
    first [solve [Left; nlogn_branch tac] | solve [Right; nlogn_branch tac]]
  | _ => solve [tac]
  end.

Ltac nlogn_local_branch tac :=
  lazymatch goal with
  | |- _ |-- _ || _ =>
    first [solve [Left; nlogn_local_branch tac] | solve [Right; nlogn_local_branch tac]]
  | |- _ |-- (@exp ?T ?Q) => fail
  | _ => solve [tac]
  end.

Ltac nlogn_cancel :=
  elim_emp; sepcon_right_assoc;
  repeat match goal with
  | |- ?P ** _ |-- _ => progress (cancel P)
  | |- ?P |-- ?P => cancel
  end; try cancel.


Lemma proof_of_mergeHeightIndexRunsNLogN_entail_wit_1_split_goal_1 : mergeHeightIndexRunsNLogN_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply merge_prefix_init__merge_core; eauto; lia.
Qed.

Lemma proof_of_mergeHeightIndexRunsNLogN_entail_wit_1 : mergeHeightIndexRunsNLogN_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mergeHeightIndexRunsNLogN_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_mergeHeightIndexRunsNLogN_entail_wit_2_1_split_goal_1 : mergeHeightIndexRunsNLogN_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply (merge_prefix_take_left__merge_core
    source_h source_i dest0_h dest0_i dest_h dest_i
    left middle right i j
    (left + (i - left) + (j - middle))).
  - exact PreH5.
  - lia.
  - lia.
  - exact PreH8.
  - exact PreH9.
  - exact PreH10.
  - exact PreH11.
  - exact PreH3.
  - exact PreH13.
  - exact PreH14.
  - lia.
  - reflexivity.
  - rewrite <- PreH16. exact PreH19.
  - right. lia.
Qed.

Lemma proof_of_mergeHeightIndexRunsNLogN_entail_wit_2_1_split_goal_2 : mergeHeightIndexRunsNLogN_entail_wit_2_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth. lia.
Qed.

Lemma proof_of_mergeHeightIndexRunsNLogN_entail_wit_2_1_split_goal_3 : mergeHeightIndexRunsNLogN_entail_wit_2_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth. lia.
Qed.

Lemma proof_of_mergeHeightIndexRunsNLogN_entail_wit_2_1 : mergeHeightIndexRunsNLogN_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mergeHeightIndexRunsNLogN_entail_wit_2_1_split_goal_1.
  - Goal_apply proof_of_mergeHeightIndexRunsNLogN_entail_wit_2_1_split_goal_2.
  - Goal_apply proof_of_mergeHeightIndexRunsNLogN_entail_wit_2_1_split_goal_3.
Qed.

Lemma proof_of_mergeHeightIndexRunsNLogN_entail_wit_2_2_split_goal_1 : mergeHeightIndexRunsNLogN_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply (merge_prefix_take_right__merge_core
    source_h source_i dest0_h dest0_i dest_h dest_i
    left middle right i j
    (left + (i - left) + (j - middle))).
  - exact PreH5.
  - lia.
  - lia.
  - exact PreH8.
  - exact PreH9.
  - exact PreH10.
  - exact PreH11.
  - exact PreH12.
  - exact PreH13.
  - exact PreH2.
  - lia.
  - reflexivity.
  - rewrite <- PreH16. exact PreH19.
  - right. lia.
Qed.

Lemma proof_of_mergeHeightIndexRunsNLogN_entail_wit_2_2_split_goal_2 : mergeHeightIndexRunsNLogN_entail_wit_2_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth. lia.
Qed.

Lemma proof_of_mergeHeightIndexRunsNLogN_entail_wit_2_2_split_goal_3 : mergeHeightIndexRunsNLogN_entail_wit_2_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth. lia.
Qed.

Lemma proof_of_mergeHeightIndexRunsNLogN_entail_wit_2_2 : mergeHeightIndexRunsNLogN_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mergeHeightIndexRunsNLogN_entail_wit_2_2_split_goal_1.
  - Goal_apply proof_of_mergeHeightIndexRunsNLogN_entail_wit_2_2_split_goal_2.
  - Goal_apply proof_of_mergeHeightIndexRunsNLogN_entail_wit_2_2_split_goal_3.
Qed.

Lemma proof_of_mergeHeightIndexRunsNLogN_entail_wit_4 : mergeHeightIndexRunsNLogN_entail_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hnext :
    MergePrefixStateNLogN source_h source_i dest0_h dest0_i
      (replace_Znth output (Znth i source_h 0) dest_h)
      (replace_Znth output (Znth i source_i 0) dest_i)
      left middle right (i + 1) j (output + 1)).
  {
    eapply (merge_prefix_take_left__merge_core
      source_h source_i dest0_h dest0_i dest_h dest_i
      left middle right i j output).
    - exact PreH3.
    - lia.
    - lia.
    - exact PreH6.
    - exact PreH7.
    - exact PreH9.
    - exact PreH10.
    - exact PreH1.
    - exact PreH12.
    - exact PreH13.
    - lia.
    - exact PreH15.
    - exact PreH18.
    - left. exact PreH8.
  }
  Right.
  Exists (replace_Znth output (Znth i source_h 0) dest_h)
         (replace_Znth output (Znth i source_i 0) dest_i).
  split_pure_spatial.
  - nlogn_cancel.
  - split_pures; dump_pre_spatial;
      try assumption; try (rewrite Zlength_replace_Znth; lia); lia.
Qed.

Lemma proof_of_mergeHeightIndexRunsNLogN_entail_wit_6_split_goal_1 : mergeHeightIndexRunsNLogN_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst i.
  eapply (merge_prefix_take_right__merge_core
    source_h source_i dest0_h dest0_i dest_h dest_i
    left middle right middle j
    (left + (middle - left) + (j - middle))).
  - exact PreH3.
  - lia.
  - lia.
  - exact PreH6.
  - exact PreH7.
  - exact PreH9.
  - lia.
  - lia.
  - exact PreH12.
  - exact PreH1.
  - lia.
  - lia.
  - rewrite <- PreH15. exact PreH18.
  - left. reflexivity.
Qed.

Lemma proof_of_mergeHeightIndexRunsNLogN_entail_wit_6_split_goal_2 : mergeHeightIndexRunsNLogN_entail_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth. lia.
Qed.

Lemma proof_of_mergeHeightIndexRunsNLogN_entail_wit_6_split_goal_3 : mergeHeightIndexRunsNLogN_entail_wit_6_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth. lia.
Qed.

Lemma proof_of_mergeHeightIndexRunsNLogN_entail_wit_6 : mergeHeightIndexRunsNLogN_entail_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mergeHeightIndexRunsNLogN_entail_wit_6_split_goal_1.
  - Goal_apply proof_of_mergeHeightIndexRunsNLogN_entail_wit_6_split_goal_2.
  - Goal_apply proof_of_mergeHeightIndexRunsNLogN_entail_wit_6_split_goal_3.
Qed.

Lemma proof_of_mergeHeightIndexRunsNLogN_return_wit_1_split_goal_1 : mergeHeightIndexRunsNLogN_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst i.
  assert (j = right) by lia. subst j.
  assert (output = right) by lia. subst output.
  eapply (merge_prefix_finish__merge_core
    source_h source_i dest0_h dest0_i dest_h dest_i
    left middle right).
  - exact PreH3.
  - lia.
  - lia.
  - exact PreH6.
  - exact PreH7.
  - exact PreH9.
  - lia.
  - lia.
  - lia.
  - rewrite <- H at 3. exact PreH18.
Qed.

Lemma proof_of_mergeHeightIndexRunsNLogN_return_wit_1 : mergeHeightIndexRunsNLogN_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mergeHeightIndexRunsNLogN_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_sortHeightIndexRangeNLogN_safety_wit_3_split_goal_1 : sortHeightIndexRangeNLogN_safety_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hhalf_le :
    Z.quot (right - left) 2 <= right - left).
  { apply Z.quot_le_upper_bound; lia. }
  lia.
Qed.

Lemma proof_of_sortHeightIndexRangeNLogN_safety_wit_3_split_goal_2 : sortHeightIndexRangeNLogN_safety_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Z.quot_div_nonneg by lia.
  assert (Hhalf_pos : 0 <= (right - left) / 2).
  { apply Z.div_pos; lia. }
  lia.
Qed.

Lemma proof_of_sortHeightIndexRangeNLogN_safety_wit_3 : sortHeightIndexRangeNLogN_safety_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sortHeightIndexRangeNLogN_safety_wit_3_split_goal_1.
  - Goal_apply proof_of_sortHeightIndexRangeNLogN_safety_wit_3_split_goal_2.
Qed.

Lemma proof_of_sortHeightIndexRangeNLogN_entail_wit_1 : sortHeightIndexRangeNLogN_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray.full_Zlength bufferHeight count dest_h); Intros_p Hdest_h_len.
  prop_apply (IntArray.full_Zlength bufferIndex count dest_i); Intros_p Hdest_i_len.
  assert (Hquot_div : Z.quot (right - left) 2 = (right - left) / 2).
  { apply Z.quot_div_nonneg; lia. }
  assert (Hhalf_pos : 0 < Z.quot (right - left) 2).
  { rewrite Hquot_div. assert (1 <= (right - left) / 2).
    { apply Z.div_le_lower_bound; lia. } lia. }
  assert (Hhalf_lt : Z.quot (right - left) 2 < right - left).
  { apply Z.quot_lt_upper_bound; lia. }
  pose proof PreH3 as Hleft_result.
  pose proof PreH2 as Hright_result.
  unfold HeightIndexRangeSortResultNLogN in Hleft_result, Hright_result.
  destruct Hleft_result as [Hl0 [Hl1 [Hsame_left [Hlperm Hldesc]]]].
  rewrite SameHeightIndexOutsideNLogN_unfold in Hsame_left.
  destruct Hsame_left as [Hmid_h_len [Hmid_i_len _]].
  destruct Hright_result as [Hr0 [Hr1 [Hsame_right [Hrperm Hrdesc]]]].
  rewrite SameHeightIndexOutsideNLogN_unfold in Hsame_right.
  destruct Hsame_right as [Hwork_h_len [Hwork_i_len _]].
  assert (Hcopy : CopyHeightIndexPrefixNLogN dest_h dest_i work_h_2 work_i_2 work_h_2 work_i_2 left right left).
  { rewrite CopyHeightIndexPrefixNLogN_unfold. split.
    - intros p Hp; lia.
    - intros p Hp Houtside; split; reflexivity. }
  Exists work_h work_i work_h_2 work_i_2 buffer_h buffer_i dest_h dest_i work_h_2 work_i_2.
  split_pure_spatial.
  - nlogn_cancel.
  - split_pures; dump_pre_spatial; try lia; assumption.
Qed.

Lemma proof_of_sortHeightIndexRangeNLogN_entail_wit_2 : sortHeightIndexRangeNLogN_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hcopy_next :
    CopyHeightIndexPrefixNLogN
      buffer_h buffer_i work_h work_i
      (replace_Znth k (Znth k buffer_h 0) work_h1)
      (replace_Znth k (Znth k buffer_i 0) work_i1)
      left right (k + 1)).
  { rewrite CopyHeightIndexPrefixNLogN_unfold in PreH20 |- *.
    destruct PreH20 as [Hprefix Houtside]. split.
    - intros p Hp. destruct (Z.eq_dec p k) as [-> | Hpk].
      + split; rewrite (Znth_replace_Znth_Same 0) by lia; reflexivity.
      + destruct (Hprefix p ltac:(lia)) as [Hph Hpi].
        split.
        * rewrite (Znth_replace_Znth_Diff 0) by lia. exact Hph.
        * rewrite (Znth_replace_Znth_Diff 0) by lia. exact Hpi.
    - intros p Hp Hrange.
      destruct (Houtside p Hp ltac:(lia)) as [Hph Hpi].
      split.
      + rewrite (Znth_replace_Znth_Diff 0) by lia. exact Hph.
      + rewrite (Znth_replace_Znth_Diff 0) by lia. exact Hpi. }
  Exists work_mid_h work_mid_i work_h work_i buffer0_h buffer0_i buffer_h buffer_i (replace_Znth k (Znth k buffer_h 0) work_h1) (replace_Znth k (Znth k buffer_i 0) work_i1).
  split_pure_spatial.
  - nlogn_cancel.
  - split_pures; dump_pre_spatial;
      try rewrite Zlength_replace_Znth; try lia; try assumption.
Qed.

Lemma proof_of_sortHeightIndexRangeNLogN_return_wit_1_split_goal_1 : sortHeightIndexRangeNLogN_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold HeightIndexRangeSortResultNLogN,
    HeightIndexRangePermutationNLogN, HeightIndexRangeDescendingNLogN.
  rewrite SameHeightIndexOutsideNLogN_unfold.
  split; [lia |].
  split; [lia |].
  split.
  - split; [reflexivity |].
    split; [reflexivity |].
    intros p Hp Houtside. split; reflexivity.
  - split.
    + apply Permutation_refl.
    + intros p q Hp Hpq Hq.
      assert (p = q) by lia. subst q. lia.
Qed.

Lemma proof_of_sortHeightIndexRangeNLogN_return_wit_1 : sortHeightIndexRangeNLogN_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sortHeightIndexRangeNLogN_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_sortHeightIndexRangeNLogN_return_wit_2_split_goal_1 : sortHeightIndexRangeNLogN_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hk : k = right) by lia. subst k.
  assert (HoutH : Zlength work_h1 = Zlength work0_h).
  {
    pose proof PreH17 as Hsort.
    unfold HeightIndexRangeSortResultNLogN,
      SameHeightIndexOutsideNLogN in Hsort.
    intuition lia.
  }
  assert (HoutI : Zlength work_i1 = Zlength work0_i).
  {
    pose proof PreH17 as Hsort.
    unfold HeightIndexRangeSortResultNLogN,
      SameHeightIndexOutsideNLogN in Hsort.
    intuition lia.
  }
  eapply sort_range_after_merge_copy__sort_copy with
    (mid_h := work_mid_h) (mid_i := work_mid_i)
    (work_h := work_h) (work_i := work_i)
    (buffer0_h := buffer0_h) (buffer0_i := buffer0_i)
    (buffer_h := buffer_h) (buffer_i := buffer_i)
    (middle := middle); eauto; lia.
Qed.

Lemma proof_of_sortHeightIndexRangeNLogN_return_wit_2 : sortHeightIndexRangeNLogN_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sortHeightIndexRangeNLogN_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_1_pure_split_goal_1 : sortHeightIndexRangeNLogN_partial_solve_wit_1_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hhalf : 0 <= (right - left) / 2).
  { apply Z.div_pos; lia. }
  dump_pre_spatial.
  rewrite Z.quot_div_nonneg by lia. lia.
Qed.

Lemma proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_1_pure_split_goal_2 : sortHeightIndexRangeNLogN_partial_solve_wit_1_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hhalf : (right - left) / 2 <= right - left).
  { apply Z.div_le_upper_bound; lia. }
  dump_pre_spatial.
  rewrite Z.quot_div_nonneg by lia. lia.
Qed.

Lemma proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_1_pure : sortHeightIndexRangeNLogN_partial_solve_wit_1_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_1_pure_split_goal_1.
  - Goal_apply proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_1_pure_split_goal_2.
Qed.

Lemma proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_2_pure_split_goal_1 : sortHeightIndexRangeNLogN_partial_solve_wit_2_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold HeightIndexRangeSortResultNLogN in PreH9.
  destruct PreH9 as [_ [_ [Houtside _]]].
  unfold SameHeightIndexOutsideNLogN in Houtside.
  destruct Houtside as [Hlen _].
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_2_pure_split_goal_2 : sortHeightIndexRangeNLogN_partial_solve_wit_2_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold HeightIndexRangeSortResultNLogN in PreH9.
  destruct PreH9 as [_ [_ [Houtside _]]].
  unfold SameHeightIndexOutsideNLogN in Houtside.
  destruct Houtside as [_ [Hlen _]].
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_2_pure_split_goal_3 : sortHeightIndexRangeNLogN_partial_solve_wit_2_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength bufferHeight count buffer_h).
  Intros_p Hlen. dump_pre_spatial. exact Hlen.
Qed.

Lemma proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_2_pure_split_goal_4 : sortHeightIndexRangeNLogN_partial_solve_wit_2_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength bufferIndex count buffer_i).
  Intros_p Hlen. dump_pre_spatial. exact Hlen.
Qed.

Lemma proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_2_pure_split_goal_5 : sortHeightIndexRangeNLogN_partial_solve_wit_2_pure_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hhalf : 0 <= (right - left) / 2).
  { apply Z.div_pos; lia. }
  dump_pre_spatial.
  rewrite Z.quot_div_nonneg by lia. lia.
Qed.

Lemma proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_2_pure_split_goal_6 : sortHeightIndexRangeNLogN_partial_solve_wit_2_pure_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hhalf : (right - left) / 2 <= right - left).
  { apply Z.div_le_upper_bound; lia. }
  dump_pre_spatial.
  rewrite Z.quot_div_nonneg by lia. lia.
Qed.

Lemma proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_2_pure : sortHeightIndexRangeNLogN_partial_solve_wit_2_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_2_pure_split_goal_1.
  - Goal_apply proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_2_pure_split_goal_2.
  - Goal_apply proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_2_pure_split_goal_3.
  - Goal_apply proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_2_pure_split_goal_4.
  - Goal_apply proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_2_pure_split_goal_5.
  - Goal_apply proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_2_pure_split_goal_6.
Qed.

Lemma proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_3_pure_split_goal_1 : sortHeightIndexRangeNLogN_partial_solve_wit_3_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength workHeight count work_h_2); Intros_p Hwh.
  prop_apply_p (IntArray.full_Zlength workIndex count work_i_2); Intros_p Hwi.
  prop_apply_p (IntArray.full_Zlength bufferHeight count buffer_h); Intros_p Hbh.
  prop_apply_p (IntArray.full_Zlength bufferIndex count buffer_i); Intros_p Hbi.
  dump_pre_spatial.
  assert (Hhalf_pos : 0 < Z.quot (right - left) 2).
  { rewrite Z.quot_div_nonneg by lia.
    assert (1 <= (right - left) / 2) by (apply Z.div_le_lower_bound; lia). lia. }
  assert (Hhalf_lt : Z.quot (right - left) 2 < right - left).
  { apply Z.quot_lt_upper_bound; lia. }
  try lia.

Qed.

Lemma proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_3_pure_split_goal_2 : sortHeightIndexRangeNLogN_partial_solve_wit_3_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength workHeight count work_h_2); Intros_p Hwh.
  prop_apply_p (IntArray.full_Zlength workIndex count work_i_2); Intros_p Hwi.
  prop_apply_p (IntArray.full_Zlength bufferHeight count buffer_h); Intros_p Hbh.
  prop_apply_p (IntArray.full_Zlength bufferIndex count buffer_i); Intros_p Hbi.
  dump_pre_spatial.
  assert (Hhalf_pos : 0 < Z.quot (right - left) 2).
  { rewrite Z.quot_div_nonneg by lia.
    assert (1 <= (right - left) / 2) by (apply Z.div_le_lower_bound; lia). lia. }
  assert (Hhalf_lt : Z.quot (right - left) 2 < right - left).
  { apply Z.quot_lt_upper_bound; lia. }
  try lia.

Qed.

Lemma proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_3_pure_split_goal_3 : sortHeightIndexRangeNLogN_partial_solve_wit_3_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength workHeight count work_h_2); Intros_p Hwh.
  prop_apply_p (IntArray.full_Zlength workIndex count work_i_2); Intros_p Hwi.
  prop_apply_p (IntArray.full_Zlength bufferHeight count buffer_h); Intros_p Hbh.
  prop_apply_p (IntArray.full_Zlength bufferIndex count buffer_i); Intros_p Hbi.
  dump_pre_spatial.
  assert (Hhalf_pos : 0 < Z.quot (right - left) 2).
  { rewrite Z.quot_div_nonneg by lia.
    assert (1 <= (right - left) / 2) by (apply Z.div_le_lower_bound; lia). lia. }
  assert (Hhalf_lt : Z.quot (right - left) 2 < right - left).
  { apply Z.quot_lt_upper_bound; lia. }
  try lia.

Qed.

Lemma proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_3_pure_split_goal_4 : sortHeightIndexRangeNLogN_partial_solve_wit_3_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength workHeight count work_h_2); Intros_p Hwh.
  prop_apply_p (IntArray.full_Zlength workIndex count work_i_2); Intros_p Hwi.
  prop_apply_p (IntArray.full_Zlength bufferHeight count buffer_h); Intros_p Hbh.
  prop_apply_p (IntArray.full_Zlength bufferIndex count buffer_i); Intros_p Hbi.
  dump_pre_spatial.
  assert (Hhalf_pos : 0 < Z.quot (right - left) 2).
  { rewrite Z.quot_div_nonneg by lia.
    assert (1 <= (right - left) / 2) by (apply Z.div_le_lower_bound; lia). lia. }
  assert (Hhalf_lt : Z.quot (right - left) 2 < right - left).
  { apply Z.quot_lt_upper_bound; lia. }
  try lia.

Qed.

Lemma proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_3_pure_split_goal_5 : sortHeightIndexRangeNLogN_partial_solve_wit_3_pure_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength workHeight count work_h_2); Intros_p Hwh.
  prop_apply_p (IntArray.full_Zlength workIndex count work_i_2); Intros_p Hwi.
  prop_apply_p (IntArray.full_Zlength bufferHeight count buffer_h); Intros_p Hbh.
  prop_apply_p (IntArray.full_Zlength bufferIndex count buffer_i); Intros_p Hbi.
  dump_pre_spatial.
  assert (Hhalf_pos : 0 < Z.quot (right - left) 2).
  { rewrite Z.quot_div_nonneg by lia.
    assert (1 <= (right - left) / 2) by (apply Z.div_le_lower_bound; lia). lia. }
  assert (Hhalf_lt : Z.quot (right - left) 2 < right - left).
  { apply Z.quot_lt_upper_bound; lia. }
  try lia.

Qed.

Lemma proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_3_pure_split_goal_6 : sortHeightIndexRangeNLogN_partial_solve_wit_3_pure_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength workHeight count work_h_2); Intros_p Hwh.
  prop_apply_p (IntArray.full_Zlength workIndex count work_i_2); Intros_p Hwi.
  prop_apply_p (IntArray.full_Zlength bufferHeight count buffer_h); Intros_p Hbh.
  prop_apply_p (IntArray.full_Zlength bufferIndex count buffer_i); Intros_p Hbi.
  dump_pre_spatial.
  assert (Hhalf_pos : 0 < Z.quot (right - left) 2).
  { rewrite Z.quot_div_nonneg by lia.
    assert (1 <= (right - left) / 2) by (apply Z.div_le_lower_bound; lia). lia. }
  assert (Hhalf_lt : Z.quot (right - left) 2 < right - left).
  { apply Z.quot_lt_upper_bound; lia. }
  try lia.

Qed.

Lemma proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_3_pure_split_goal_7 : sortHeightIndexRangeNLogN_partial_solve_wit_3_pure_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength workHeight count work_h_2); Intros_p Hwh.
  prop_apply_p (IntArray.full_Zlength workIndex count work_i_2); Intros_p Hwi.
  prop_apply_p (IntArray.full_Zlength bufferHeight count buffer_h); Intros_p Hbh.
  prop_apply_p (IntArray.full_Zlength bufferIndex count buffer_i); Intros_p Hbi.
  dump_pre_spatial.
  assert (Hhalf_pos : 0 < Z.quot (right - left) 2).
  { rewrite Z.quot_div_nonneg by lia.
    assert (1 <= (right - left) / 2) by (apply Z.div_le_lower_bound; lia). lia. }
  assert (Hhalf_lt : Z.quot (right - left) 2 < right - left).
  { apply Z.quot_lt_upper_bound; lia. }
  try lia.
  eapply range_sort_left_desc__sort_recursion; [exact PreH10 | exact PreH9 | lia].
Qed.

Lemma proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_3_pure_split_goal_8 : sortHeightIndexRangeNLogN_partial_solve_wit_3_pure_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength workHeight count work_h_2); Intros_p Hwh.
  prop_apply_p (IntArray.full_Zlength workIndex count work_i_2); Intros_p Hwi.
  prop_apply_p (IntArray.full_Zlength bufferHeight count buffer_h); Intros_p Hbh.
  prop_apply_p (IntArray.full_Zlength bufferIndex count buffer_i); Intros_p Hbi.
  dump_pre_spatial.
  assert (Hhalf_pos : 0 < Z.quot (right - left) 2).
  { rewrite Z.quot_div_nonneg by lia.
    assert (1 <= (right - left) / 2) by (apply Z.div_le_lower_bound; lia). lia. }
  assert (Hhalf_lt : Z.quot (right - left) 2 < right - left).
  { apply Z.quot_lt_upper_bound; lia. }
  try lia.
  unfold HeightIndexRangeSortResultNLogN in PreH9; tauto.
Qed.

Lemma proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_3_pure : sortHeightIndexRangeNLogN_partial_solve_wit_3_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_3_pure_split_goal_1.
  - Goal_apply proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_3_pure_split_goal_2.
  - Goal_apply proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_3_pure_split_goal_3.
  - Goal_apply proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_3_pure_split_goal_4.
  - Goal_apply proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_3_pure_split_goal_5.
  - Goal_apply proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_3_pure_split_goal_6.
  - Goal_apply proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_3_pure_split_goal_7.
  - Goal_apply proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_3_pure_split_goal_8.
Qed.
