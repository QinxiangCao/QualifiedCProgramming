From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr Require Import quicksort_goal.
From SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr Require Import quicksort_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_lib.
Local Open Scope sac.

Lemma proof_of_compare_int_return_wit_1_split_goal_1 : compare_int_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold int_comparison. right. left. split; lia.
Qed.

Lemma proof_of_compare_int_return_wit_1 : compare_int_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_compare_int_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_compare_int_return_wit_2_split_goal_1 : compare_int_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold int_comparison. right. right. split; lia.
Qed.

Lemma proof_of_compare_int_return_wit_2 : compare_int_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_compare_int_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_compare_int_return_wit_3_split_goal_1 : compare_int_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold int_comparison. left. split; lia.
Qed.

Lemma proof_of_compare_int_return_wit_3 : compare_int_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_compare_int_return_wit_3_split_goal_1.
Qed.

Lemma proof_of_partition_entail_wit_1_split_goal_1 : partition_entail_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_partition_entail_wit_1_split_goal_2 : partition_entail_wit_1_split_goal_2.
Proof. Abort.

Lemma proof_of_partition_entail_wit_1_split_goal_3 : partition_entail_wit_1_split_goal_3.
Proof. Abort.

Lemma proof_of_partition_entail_wit_1_split_goal_4 : partition_entail_wit_1_split_goal_4.
Proof. Abort.

Lemma proof_of_partition_entail_wit_1 : partition_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst cmp.
  Exists l.
  apply derivable1s_andp_mono.
  - replace (low - 1 + 1) with low by lia.
    rewrite Zsublist_nil by lia.
    split_pure_spatial.
    + cancel (IntArray.full arr n l).
    + split_pures; dump_pre_spatial;
        first [reflexivity | assumption | lia | apply Permutation_refl |
               apply same_outside_range_refl | constructor].
  - unfold derivable1, andp. intros st Hspec. split; exact Hspec.
Qed.

Lemma proof_of_partition_entail_wit_2_1_split_goal_1 : partition_entail_wit_2_1_split_goal_1.
Proof. Abort.

Lemma proof_of_partition_entail_wit_2_1_split_goal_2 : partition_entail_wit_2_1_split_goal_2.
Proof. Abort.

Lemma proof_of_partition_entail_wit_2_1_split_goal_3 : partition_entail_wit_2_1_split_goal_3.
Proof. Abort.

Lemma proof_of_partition_entail_wit_2_1_split_goal_4 : partition_entail_wit_2_1_split_goal_4.
Proof. Abort.

Lemma proof_of_partition_entail_wit_2_1_split_goal_5 : partition_entail_wit_2_1_split_goal_5.
Proof. Abort.

Lemma proof_of_partition_entail_wit_2_1 : partition_entail_wit_2_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  set (changed := replace_Znth j (Znth (i+1) l1 0)
    (replace_Znth (i+1) (Znth j l1 0) l1)).
  Exists changed.
  apply derivable1s_andp_mono.
  - prop_apply_p (IntArray.full_Zlength arr n changed).
    Intros_p Hlen.
    assert (Hlength : Zlength l1 = n).
    { unfold changed in Hlen. rewrite !Zlength_replace_Znth in Hlen. exact Hlen. }
    assert (Hle : Znth j l1 0 <= pivot).
    { unfold int_comparison in PreH2. destruct PreH2 as [[? ?] | [[? ?] | [? ?]]]; lia. }
    assert (Hperm : Permutation l changed).
    { eapply Permutation_trans; [exact PreH11 |].
      unfold changed. apply lomuto_permutation_swap_Znth; lia. }
    assert (Hsame : same_outside_range l changed low high).
    { eapply same_outside_range_trans; [exact PreH12 |].
      unfold changed. apply same_outside_range_swap_inside; lia. }
    assert (Hhigh : Znth high changed 0 = pivot).
    { unfold changed. rewrite !Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia).
      exact PreH13. }
    assert (Hprefix : Forall (Z.ge pivot) (sublist low ((i+1)+1) changed)).
    { unfold changed. apply swap_prefix__partition_transition; try lia. exact PreH14. }
    assert (Hmiddle : Forall (Z.lt pivot) (sublist ((i+1)+1) (j+1) changed)).
    { unfold changed. apply swap_middle__partition_transition; try lia. exact PreH15. }
    split_pure_spatial.
    + cancel (IntArray.full arr n changed).
    + split_pures; dump_pre_spatial; first [assumption | lia].
  - unfold derivable1, andp. intros st Hcontracts.
    exact (proj2 (proj2 Hcontracts)).
Qed.

Lemma proof_of_partition_entail_wit_2_2_split_goal_1 : partition_entail_wit_2_2_split_goal_1.
Proof. Abort.

Lemma proof_of_partition_entail_wit_2_2 : partition_entail_wit_2_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l1.
  apply derivable1s_andp_mono.
  - assert (Hmiddle : Forall (Z.lt pivot) (sublist (i+1) (j+1) l1)).
    { eapply forall_extend__partition_transition; [lia | exact PreH15 |].
      unfold int_comparison in PreH2.
      destruct PreH2 as [[? ?] | [[? ?] | [? ?]]]; lia. }
    split_pure_spatial.
    + cancel (IntArray.full arr n l1).
    + split_pures; dump_pre_spatial; first [assumption | lia].
  - unfold derivable1, andp. intros st Hcontracts.
    exact (proj2 (proj2 Hcontracts)).
Qed.

Lemma proof_of_partition_return_wit_1_split_goal_1 : partition_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_partition_return_wit_1_split_goal_2 : partition_return_wit_1_split_goal_2.
Proof. Abort.

Lemma proof_of_partition_return_wit_1_split_goal_3 : partition_return_wit_1_split_goal_3.
Proof. Abort.

Lemma proof_of_partition_return_wit_1 : partition_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hj : j = high) by lia. subst j.
  set (changed := replace_Znth high (Znth (i+1) l1 0)
    (replace_Znth (i+1) (Znth high l1 0) l1)).
  Exists changed.
  apply derivable1s_andp_mono.
  - prop_apply_p (IntArray.full_Zlength arr n changed).
    Intros_p Hlen.
    assert (Hlength : Zlength l1 = n).
    { unfold changed in Hlen. rewrite !Zlength_replace_Znth in Hlen. exact Hlen. }
    assert (Hperm : Permutation l changed).
    { eapply Permutation_trans; [exact PreH9 |].
      unfold changed. apply lomuto_permutation_swap_Znth; lia. }
    assert (Hsame : same_outside_range l changed low high).
    { eapply same_outside_range_trans; [exact PreH10 |].
      unfold changed. apply same_outside_range_swap_inside; lia. }
    assert (Hpart : partitioned_at changed low high (i+1)).
    { unfold changed. eapply partitioned_at_after_lomuto_final_swap with (pivot := pivot);
        try lia.
      - intros k Hk. pose proof (proj1 (quicksort_Forall_sublist (Z.ge pivot) l1 low (i+1)
          ltac:(lia) ltac:(lia)) PreH12 k ltac:(lia)) as Hbound. lia.
      - intros k Hk. pose proof (proj1 (quicksort_Forall_sublist (Z.lt pivot) l1 (i+1) high
          ltac:(lia) ltac:(lia)) PreH13 k ltac:(lia)) as Hbound. lia. }
    split_pure_spatial.
    + cancel (IntArray.full arr n changed).
    + split_pures; dump_pre_spatial; first [assumption | lia].
  - unfold derivable1, andp. intros st Hspec. exact (proj2 Hspec).
Qed.

Lemma proof_of_partition_which_implies_wit_1 : partition_which_implies_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold derivable1, andp. intros st [Hemp Hspec].
  split; [exact Hemp |].
  split.
  - exact (int_compare_spec_unfold__callback_contract cmp st Hspec).
  - exact Hspec.
Qed.

Lemma proof_of_quicksort_range_return_wit_1_split_goal_1 : quicksort_range_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_quicksort_range_return_wit_1_split_goal_2 : quicksort_range_return_wit_1_split_goal_2.
Proof. Abort.

Lemma proof_of_quicksort_range_return_wit_1_split_goal_3 : quicksort_range_return_wit_1_split_goal_3.
Proof. Abort.

Lemma proof_of_quicksort_range_return_wit_1 : quicksort_range_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l1_3.
  apply derivable1s_andp_mono.
  - prop_apply_p (IntArray.full_Zlength arr n l1_3).
    Intros_p Hlen.
    assert (Hsorted : range_nondecreasing l1_3 left right).
    { eapply (combine_both__recursive_combine l1 l1_2 l1_3 left right retval); eauto; lia. }
    assert (Hsame : same_outside_range l l1_3 left right).
    { eapply same_outside_range_trans; [exact PreH12 |].
      eapply same_outside_range_trans.
      - eapply (same_outside_range_weaken l1 l1_2 left (retval-1) left right); [lia | lia | exact PreH6].
      - eapply (same_outside_range_weaken _ _ (retval+1) right left right); [lia | lia | exact PreH2]. }
    assert (Hperm : Permutation l l1_3).
    { eapply Permutation_trans; [exact PreH11 |].
      eapply Permutation_trans; eauto. }
    split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto].
  - apply derivable1_andp_elim1.
Qed.

Lemma proof_of_quicksort_range_return_wit_2_split_goal_1 : quicksort_range_return_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_quicksort_range_return_wit_2_split_goal_2 : quicksort_range_return_wit_2_split_goal_2.
Proof. Abort.

Lemma proof_of_quicksort_range_return_wit_2_split_goal_3 : quicksort_range_return_wit_2_split_goal_3.
Proof. Abort.

Lemma proof_of_quicksort_range_return_wit_2 : quicksort_range_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l1_2.
  apply derivable1s_andp_mono.
  - prop_apply_p (IntArray.full_Zlength arr n l1_2).
    Intros_p Hlen.
    assert (Hsorted : range_nondecreasing l1_2 left right).
    { eapply (combine_right__recursive_combine l1 l1_2 left right retval); eauto; lia. }
    assert (Hsame : same_outside_range l l1_2 left right).
    { eapply same_outside_range_trans; [exact PreH9 |].
      eapply (same_outside_range_weaken _ _ (retval+1) right left right); [lia | lia | exact PreH2]. }
    assert (Hperm : Permutation l l1_2).
    { eapply Permutation_trans; eauto. }
    split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto].
  - apply derivable1_andp_elim1.
Qed.

Lemma proof_of_quicksort_range_return_wit_3_split_goal_1 : quicksort_range_return_wit_3_split_goal_1.
Proof. Abort.

Lemma proof_of_quicksort_range_return_wit_3_split_goal_2 : quicksort_range_return_wit_3_split_goal_2.
Proof. Abort.

Lemma proof_of_quicksort_range_return_wit_3_split_goal_3 : quicksort_range_return_wit_3_split_goal_3.
Proof. Abort.

Lemma proof_of_quicksort_range_return_wit_3 : quicksort_range_return_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l1_2.
  apply derivable1s_andp_mono.
  - prop_apply_p (IntArray.full_Zlength arr n l1_2).
    Intros_p Hlen.
    pose proof (proj1 PreH3) as Hlength.
    assert (Hsorted : range_nondecreasing l1_2 left right).
    { eapply quicksort_partition_combine_left_only_local with (p := retval).
      - exact PreH13.
      - lia.
      - lia.
      - eapply partitioned_at_preserved_by_left_local; eauto; lia.
      - exact PreH4. }
    assert (Hsame : same_outside_range l l1_2 left right).
    { eapply same_outside_range_trans; [exact PreH9 |].
      eapply (same_outside_range_weaken _ _ left (retval-1) left right);
        [lia | lia | exact PreH3]. }
    assert (Hperm : Permutation l l1_2).
    { eapply Permutation_trans; [exact PreH8 | exact PreH2]. }
    split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto].
  - apply derivable1_andp_elim1.
Qed.

Lemma proof_of_quicksort_range_return_wit_4_split_goal_1 : quicksort_range_return_wit_4_split_goal_1.
Proof. Abort.

Lemma proof_of_quicksort_range_return_wit_4_split_goal_2 : quicksort_range_return_wit_4_split_goal_2.
Proof. Abort.

Lemma proof_of_quicksort_range_return_wit_4_split_goal_3 : quicksort_range_return_wit_4_split_goal_3.
Proof. Abort.

Lemma proof_of_quicksort_range_return_wit_4 : quicksort_range_return_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l.
  apply derivable1s_andp_mono.
  - split_pure_spatial.
    + cancel (IntArray.full arr n l).
    + split_pures; dump_pre_spatial.
      * apply Permutation_refl.
      * apply same_outside_range_refl.
      * unfold range_nondecreasing. intros i j Hi Hij Hj.
        assert (i = j) by lia. subst. lia.
  - unfold derivable1. intros st Hspec. exact Hspec.
Qed.

Lemma proof_of_quicksort_return_wit_1_split_goal_1 : quicksort_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_quicksort_return_wit_1 : quicksort_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l1.
  apply derivable1s_andp_mono.
  - prop_apply_p (IntArray.full_Zlength arr n l1).
    Intros_p Hlen.
    assert (Hinc : increasing l1).
    { apply range_nondecreasing_full_to_increasing.
      rewrite Hlen. exact PreH3. }
    split_pure_spatial.
    + cancel (IntArray.full arr n l1).
    + split_pures; dump_pre_spatial; assumption.
  - unfold derivable1, andp. intros st Hspec. exact (proj1 Hspec).
Qed.

Lemma proof_of_quicksort_return_wit_2_split_goal_1 : quicksort_return_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_quicksort_return_wit_2_split_goal_2 : quicksort_return_wit_2_split_goal_2.
Proof. Abort.

Lemma proof_of_quicksort_return_wit_2 : quicksort_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l.
  apply derivable1s_andp_mono.
  - prop_apply_p (IntArray.full_Zlength arr n l).
    Intros_p Hlen.
    assert (Hinc : increasing l).
    { apply range_nondecreasing_full_to_increasing.
      unfold range_nondecreasing. intros i j Hi Hij Hj. lia. }
    split_pure_spatial.
    + cancel (IntArray.full arr n l).
    + split_pures; dump_pre_spatial; [apply Permutation_refl | exact Hinc].
  - unfold derivable1. intros st Hspec. exact Hspec.
Qed.

