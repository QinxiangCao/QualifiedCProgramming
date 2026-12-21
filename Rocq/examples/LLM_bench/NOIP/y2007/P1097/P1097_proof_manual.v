From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2007.P1097 Require Import P1097_goal.
From SimpleC.EE.LLM_bench.NOIP.y2007.P1097 Require Import P1097_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2007.P1097.P1097_lib.
Local Open Scope sac.

Lemma proof_of_sift_down_entail_wit_1_split_goal_1 : sift_down_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(apply Permutation_refl).
Qed.

Lemma proof_of_sift_down_entail_wit_1 : sift_down_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_sift_down_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_sift_down_entail_wit_2_1 : sift_down_entail_wit_2_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray.full_Zlength values n
    (replace_Znth (2 * root_2 + 1 + 1) (Znth root_2 current 0)
      (replace_Znth root_2 (Znth (2 * root_2 + 1 + 1) current 0) current))).
  Intros_p Hlen.
  rewrite !Zlength_replace_Znth in Hlen.
  Exists (replace_Znth (2 * root_2 + 1 + 1) (Znth root_2 current 0)
    (replace_Znth root_2 (Znth (2 * root_2 + 1 + 1) current 0) current)).
  split_pure_spatial.
  - cancel (IntArray.full values n
      (replace_Znth (2 * root_2 + 1 + 1) (Znth root_2 current 0)
        (replace_Znth root_2 (Znth (2 * root_2 + 1 + 1) current 0) current))).
  - split_pures; dump_pre_spatial; try solve [assumption | lia].
    + eapply Permutation_trans; [eassumption | apply swap_perm__sift_swap; lia].
    + apply ready_after_swap__sift_swap; try assumption; try lia.
      * unfold HeapChild; right; lia.
      * intros c Hbound [Heq|Heq];
          first [replace c with (2 * root_2 + 1) in * by lia | replace c with (2 * root_2 + 1 + 1) in * by lia]; lia.
    + intros Hordered. apply swap_suffix__sift_swap; try lia.
      now apply PreH13.
Qed.

Lemma proof_of_sift_down_entail_wit_2_2 : sift_down_entail_wit_2_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray.full_Zlength values n
    (replace_Znth (2 * root_2 + 1) (Znth root_2 current 0)
      (replace_Znth root_2 (Znth (2 * root_2 + 1) current 0) current))).
  Intros_p Hlen.
  rewrite !Zlength_replace_Znth in Hlen.
  Exists (replace_Znth (2 * root_2 + 1) (Znth root_2 current 0)
    (replace_Znth root_2 (Znth (2 * root_2 + 1) current 0) current)).
  split_pure_spatial.
  - cancel (IntArray.full values n
      (replace_Znth (2 * root_2 + 1) (Znth root_2 current 0)
        (replace_Znth root_2 (Znth (2 * root_2 + 1) current 0) current))).
  - split_pures; dump_pre_spatial; try solve [assumption | lia].
    + eapply Permutation_trans; [eassumption | apply swap_perm__sift_swap; lia].
    + apply ready_after_swap__sift_swap; try assumption; try lia.
      * unfold HeapChild; left; lia.
      * intros c Hbound [Heq|Heq];
          first [replace c with (2 * root_2 + 1) in * by lia | replace c with (2 * root_2 + 1 + 1) in * by lia]; lia.
    + intros Hordered. apply swap_suffix__sift_swap; try lia.
      now apply PreH12.
Qed.

Lemma proof_of_sift_down_entail_wit_2_3 : sift_down_entail_wit_2_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray.full_Zlength values n
    (replace_Znth (2 * root_2 + 1) (Znth root_2 current 0)
      (replace_Znth root_2 (Znth (2 * root_2 + 1) current 0) current))).
  Intros_p Hlen.
  rewrite !Zlength_replace_Znth in Hlen.
  Exists (replace_Znth (2 * root_2 + 1) (Znth root_2 current 0)
    (replace_Znth root_2 (Znth (2 * root_2 + 1) current 0) current)).
  split_pure_spatial.
  - cancel (IntArray.full values n
      (replace_Znth (2 * root_2 + 1) (Znth root_2 current 0)
        (replace_Znth root_2 (Znth (2 * root_2 + 1) current 0) current))).
  - split_pures; dump_pre_spatial; try solve [assumption | lia].
    + eapply Permutation_trans; [eassumption | apply swap_perm__sift_swap; lia].
    + apply ready_after_swap__sift_swap; try assumption; try lia.
      * unfold HeapChild; left; lia.
      * intros c Hbound [Heq|Heq];
          first [replace c with (2 * root_2 + 1) in * by lia | replace c with (2 * root_2 + 1 + 1) in * by lia]; lia.
    + intros Hordered. apply swap_suffix__sift_swap; try lia.
      now apply PreH13.
Qed.

Lemma proof_of_sift_down_return_wit_1_split_goal_1 : sift_down_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold HeapRange.
  intros parent child Hparent Hchild Hedge.
  match goal with H : SiftReady _ _ _ _ |- _ =>
    destruct H as [Hordered _]
  end.
  destruct (Z.eq_dec parent root_2) as [-> | Hdifferent].
  - destruct Hedge as [Hleft | Hright]; subst child.
    all: try solve [lia].
    all: replace (2 * root_2 + 2) with (2 * root_2 + 1 + 1) by lia.
    all: lia.
  - eapply Hordered; eassumption.
Qed.

Lemma proof_of_sift_down_return_wit_1 : sift_down_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_sift_down_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_sift_down_return_wit_2_split_goal_1 : sift_down_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold HeapRange.
  intros parent child Hparent Hchild Hedge.
  match goal with H : SiftReady _ _ _ _ |- _ =>
    destruct H as [Hordered _]
  end.
  destruct (Z.eq_dec parent root_2) as [-> | Hdifferent].
  - destruct Hedge as [Hleft | Hright]; subst child.
    all: try solve [lia].
    all: replace (2 * root_2 + 2) with (2 * root_2 + 1 + 1) by lia.
    all: lia.
  - eapply Hordered; eassumption.
Qed.

Lemma proof_of_sift_down_return_wit_2 : sift_down_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_sift_down_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_sift_down_return_wit_3_split_goal_1 : sift_down_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold HeapRange.
  intros parent child Hparent Hchild Hedge.
  match goal with H : SiftReady _ _ _ _ |- _ =>
    destruct H as [Hordered _]
  end.
  destruct (Z.eq_dec parent root_2) as [-> | Hdifferent].
  - destruct Hedge as [Hleft | Hright]; subst child.
    all: try solve [lia].
    all: replace (2 * root_2 + 2) with (2 * root_2 + 1 + 1) by lia.
    all: lia.
  - eapply Hordered; eassumption.
Qed.

Lemma proof_of_sift_down_return_wit_3 : sift_down_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_sift_down_return_wit_3_split_goal_1.
Qed.

Lemma proof_of_sift_down_return_wit_4_split_goal_1 : sift_down_return_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold HeapRange.
  intros parent child Hparent Hchild Hedge.
  match goal with H : SiftReady _ _ _ _ |- _ =>
    destruct H as [Hordered _]
  end.
  destruct (Z.eq_dec parent root_2) as [-> | Hdifferent].
  - destruct Hedge as [Hleft | Hright]; subst child.
    all: try solve [lia].
    all: replace (2 * root_2 + 2) with (2 * root_2 + 1 + 1) by lia.
    all: lia.
  - eapply Hordered; eassumption.
Qed.

Lemma proof_of_sift_down_return_wit_4 : sift_down_return_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_sift_down_return_wit_4_split_goal_1.
Qed.

Lemma proof_of_sort_values_entail_wit_1_split_goal_1 : sort_values_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold HeapRange, HeapChild.
  intros p c Hp Hc [Hchild | Hchild];
    pose proof (Z.quot_rem n 2 ltac:(lia));
    pose proof (Z.rem_bound_pos n 2 ltac:(lia) ltac:(lia));
    lia.
Qed.

Lemma proof_of_sort_values_entail_wit_1_split_goal_2 : sort_values_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_sort_values_entail_wit_1_split_goal_3 : sort_values_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: apply Z.quot_pos; lia.
Qed.

Lemma proof_of_sort_values_entail_wit_1 : sort_values_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_values_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_sort_values_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_sort_values_entail_wit_1_split_goal_3.
Qed.

Lemma proof_of_sort_values_entail_wit_2_split_goal_1 : sort_values_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: eapply Permutation_trans; eassumption.
Qed.

Lemma proof_of_sort_values_entail_wit_2 : sort_values_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_sort_values_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_sort_values_entail_wit_3 : sort_values_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength values n current).
  Intros_p Hlen.
  assert (root = 0) by lia.
  subst root.
  replace (n - 1 + 1) with n by lia.
  Exists current.
  split_pure_spatial.
  - cancel (IntArray.full values n current).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold OrderedSuffix.
    intros i j Hij Hj.
    lia.
Qed.

Lemma proof_of_sort_values_entail_wit_4 : sort_values_entail_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength values n
    (replace_Znth end_ (Znth 0 current 0)
      (replace_Znth 0 (Znth end_ current 0) current))).
  Intros_p Hlength.
  repeat rewrite update_length__heap_extract in Hlength.
  pose proof (extraction_orders__heap_extract current end_ ltac:(lia) PreH7 PreH8)
    as (Hlast & Hready & Hsuffix).
  assert (Hperm : Permutation initial (replace_Znth end_ (Znth 0 current 0)
      (replace_Znth 0 (Znth end_ current 0) current))).
  { eapply Permutation_trans; [exact PreH6|].
    apply swap_head__heap_extract; lia. }
  Exists (replace_Znth end_ (Znth 0 current 0)
    (replace_Znth 0 (Znth end_ current 0) current)).
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; first [assumption | symmetry; assumption | lia].
Qed.

Lemma proof_of_sort_values_entail_wit_5_split_goal_1 : sort_values_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (end_ - 1 + 1) with end_ by lia.
  auto.
Qed.

Lemma proof_of_sort_values_entail_wit_5_split_goal_2 : sort_values_entail_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (end_ - 1 + 1) with end_ by lia.
  assumption.
Qed.

Lemma proof_of_sort_values_entail_wit_5_split_goal_3 : sort_values_entail_wit_5_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply Permutation_trans; eassumption.
Qed.

Lemma proof_of_sort_values_entail_wit_5 : sort_values_entail_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_values_entail_wit_5_split_goal_1.
  - Goal_apply proof_of_sort_values_entail_wit_5_split_goal_2.
  - Goal_apply proof_of_sort_values_entail_wit_5_split_goal_3.
Qed.

Lemma proof_of_sort_values_return_wit_1_split_goal_1 : sort_values_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply ordered_suffix_increasing__heap_finish.
  replace 1 with (end_ + 1) by lia.
  assumption.
Qed.

Lemma proof_of_sort_values_return_wit_1 : sort_values_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_sort_values_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_sort_values_partial_solve_wit_1_pure_split_goal_1 : sort_values_partial_solve_wit_1_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (Z.quot_le_upper_bound n 2 n ltac:(lia) ltac:(lia)).
  lia.
Qed.

Lemma proof_of_sort_values_partial_solve_wit_1_pure_split_goal_2 : sort_values_partial_solve_wit_1_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold SiftReady.
  split.
  - intros p c Hp Hne Hc Hedge.
    match goal with H : HeapRange current root n |- _ => apply H end; auto; lia.
  - intros p c Hp Hc Hparent Hedge.
    unfold HeapChild in Hparent.
    lia.
Qed.

Lemma proof_of_sort_values_partial_solve_wit_1_pure : sort_values_partial_solve_wit_1_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_values_partial_solve_wit_1_pure_split_goal_1.
  - Goal_apply proof_of_sort_values_partial_solve_wit_1_pure_split_goal_2.
Qed.

Lemma proof_of_count_frequencies_entail_wit_1_split_goal_1 : count_frequencies_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  change (FrequencyTable nil nil nil).
  unfold FrequencyTable.
  split.
  - constructor.
  - split.
    + intros value Hin. inversion Hin.
    + constructor.
Qed.

Lemma proof_of_count_frequencies_entail_wit_1 : count_frequencies_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_frequencies_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_count_frequencies_entail_wit_2_split_goal_1 : count_frequencies_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace i with start by lia.
  reflexivity.
Qed.

Lemma proof_of_count_frequencies_entail_wit_2 : count_frequencies_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_frequencies_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_count_frequencies_entail_wit_4_1 : count_frequencies_entail_wit_4_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst value.
  prop_apply_p (IntArray.full_Zlength values n sorted).
  Intros_p HsortedLength.
  prop_apply_p (IntArray.full_Zlength distinct n (replace_Znth groups (Znth start sorted 0) keys)).
  Intros_p HkeysLength.
  prop_apply_p (IntArray.full_Zlength counts n (replace_Znth groups (end_ - start) frequencies)).
  Intros_p HcountsLength.
  rewrite !Zlength_replace_Znth in *.
  Exists sorted (replace_Znth groups (Znth start sorted 0) keys) (replace_Znth groups (end_ - start) frequencies).
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try solve [lia | assumption].
    eapply frequency_update__frequency_runs;
      try solve [lia | assumption | reflexivity];
      intros; first [apply PreH8; lia | apply PreH9; lia | apply PreH12; lia | apply PreH13; lia].
Qed.

Lemma proof_of_count_frequencies_entail_wit_4_2 : count_frequencies_entail_wit_4_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst value.
  prop_apply_p (IntArray.full_Zlength values n sorted).
  Intros_p HsortedLength.
  prop_apply_p (IntArray.full_Zlength distinct n (replace_Znth groups (Znth start sorted 0) keys)).
  Intros_p HkeysLength.
  prop_apply_p (IntArray.full_Zlength counts n (replace_Znth groups (end_ - start) frequencies)).
  Intros_p HcountsLength.
  rewrite !Zlength_replace_Znth in *.
  Exists sorted (replace_Znth groups (Znth start sorted 0) keys) (replace_Znth groups (end_ - start) frequencies).
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try solve [lia | assumption].
    + intros Hbounds.
      assert (HrunLast : Znth (end_ - 1) sorted 0 = Znth start sorted 0)
        by (apply PreH13; lia).
      pose proof (increasing_Znth_le__frequency_runs sorted (end_ - 1) end_
        PreH11 ltac:(lia) ltac:(lia)).
      lia.
    + eapply frequency_update__frequency_runs;
      try solve [lia | assumption | reflexivity];
      intros; first [apply PreH8; lia | apply PreH9; lia | apply PreH12; lia | apply PreH13; lia].
Qed.

Lemma proof_of_count_frequencies_return_wit_1 : count_frequencies_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength values n sorted).
  Intros_p Hlength.
  assert (Hstop : start = n) by lia.
  assert (Hpositive : 0 < groups) by (apply PreH7; lia).
  rewrite (sublist_self sorted start ltac:(lia)) in PreH11.
  Exists sorted keys frequencies.
  split_pure_spatial.
  - cancel (IntArray.full values n sorted).
    cancel (IntArray.full distinct n keys).
    cancel (IntArray.full counts n frequencies).
  - split_pures; dump_pre_spatial.
    + lia.
    + lia.
    + eapply frequency_table_perm_input__frequency_finish; eassumption.
Qed.
