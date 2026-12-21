Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Strings.String.
Require Import Stdlib.Strings.Ascii.
Require Import Stdlib.Lists.List.
Require Import Corelib.Classes.RelationClasses.
Require Import Corelib.Classes.Morphisms.
Require Import Stdlib.micromega.Psatz.
Require Import Stdlib.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.LLM_bench.NOIP.y2018.P5017 Require Import bus_goal.
From SimpleC.EE.LLM_bench.NOIP.y2018.P5017 Require Import bus_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2018.P5017.bus_lib.
Local Open Scope sac.

Lemma proof_of_swap_return_wit_1_split_goal_1 : swap_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Zlength_replace_Znth.
  lia.
Qed.

Lemma proof_of_swap_return_wit_1 : swap_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_swap_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_partition_entail_wit_1_split_goal_1 : partition_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_partition_entail_wit_1_split_goal_2 : partition_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_partition_entail_wit_1_split_goal_3 : partition_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply same_outside_range_refl.
Qed.

Lemma proof_of_partition_entail_wit_1_split_goal_4 : partition_entail_wit_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_partition_entail_wit_1 : partition_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_partition_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_partition_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_partition_entail_wit_1_split_goal_3.
  - Goal_apply proof_of_partition_entail_wit_1_split_goal_4.
Qed.

Lemma proof_of_partition_entail_wit_2_1_split_goal_1 : partition_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite <- PreH14.
  destruct (Z.eq_dec k j) as [Heq | Hneq].
  - subst k. rewrite Znth_replace_Znth_Same by (rewrite Zlength_replace_Znth; lia).
    apply PreH19. lia.
  - rewrite !Znth_replace_Znth_Diff by (repeat rewrite Zlength_replace_Znth; lia).
    apply PreH19. lia.
Qed.

Lemma proof_of_partition_entail_wit_2_1_split_goal_2 : partition_entail_wit_2_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite <- PreH14.
  destruct (Z.eq_dec k j) as [Heq | Hneq].
  - subst k. rewrite Znth_replace_Znth_Same by (rewrite Zlength_replace_Znth; lia).
    assert (i + 1 = j) as Hij by lia. rewrite Hij. exact PreH2.
  - rewrite Znth_replace_Znth_Diff by (repeat rewrite Zlength_replace_Znth; lia).
    destruct (Z.eq_dec k (i + 1)) as [Heq | Hneq2].
    + subst k. rewrite Znth_replace_Znth_Same by lia. exact PreH2.
    + rewrite Znth_replace_Znth_Diff by lia. apply PreH18. lia.
Qed.

Lemma proof_of_partition_entail_wit_2_1_split_goal_3 : partition_entail_wit_2_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply same_outside_range_trans.
  - exact PreH17.
  - apply same_outside_range_swap_inside; lia.
Qed.

Lemma proof_of_partition_entail_wit_2_1_split_goal_4 : partition_entail_wit_2_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply Permutation_trans.
  - exact PreH16.
  - apply lomuto_permutation_swap_Znth; lia.
Qed.

Lemma proof_of_partition_entail_wit_2_1_split_goal_5 : partition_entail_wit_2_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite lomuto_Znth_replace_neq.
  2: { rewrite Zlength_replace_Znth. lia. }
  2: lia.
  2: lia.
  rewrite lomuto_Znth_replace_neq by lia.
  exact PreH15.
Qed.

Lemma proof_of_partition_entail_wit_2_1 : partition_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_partition_entail_wit_2_1_split_goal_1.
  - Goal_apply proof_of_partition_entail_wit_2_1_split_goal_2.
  - Goal_apply proof_of_partition_entail_wit_2_1_split_goal_3.
  - Goal_apply proof_of_partition_entail_wit_2_1_split_goal_4.
  - Goal_apply proof_of_partition_entail_wit_2_1_split_goal_5.
Qed.

Lemma proof_of_partition_return_wit_1_split_goal_1 : partition_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite <- PreH14.
  apply (partitioned_at_after_lomuto_final_swap current low high pivot i).
  - lia.
  - lia.
  - lia.
  - lia.
  - exact PreH14.
  - exact PreH17.
  - intros k Hk. apply PreH18. lia.
Qed.

Lemma proof_of_partition_return_wit_1_split_goal_2 : partition_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite <- PreH14.
  eapply same_outside_range_trans.
  - exact PreH16.
  - apply same_outside_range_swap_inside; lia.
Qed.

Lemma proof_of_partition_return_wit_1_split_goal_3 : partition_return_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite <- PreH14.
  eapply Permutation_trans.
  - exact PreH15.
  - apply lomuto_permutation_swap_Znth; lia.
Qed.

Lemma proof_of_partition_return_wit_1 : partition_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_partition_return_wit_1_split_goal_1.
  - Goal_apply proof_of_partition_return_wit_1_split_goal_2.
  - Goal_apply proof_of_partition_return_wit_1_split_goal_3.
Qed.

Lemma proof_of_quicksort_range_return_wit_1_split_goal_1 : quicksort_range_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hpart3 : partitioned_at final_l_2 left right retval).
  { eapply partitioned_at_preserved_by_left_local; eauto; lia. }
  assert (Hpart4 : partitioned_at final_l_3 left right retval).
  { eapply partitioned_at_preserved_by_right_local; eauto; lia. }
  eapply quicksort_partition_combine_both_sides_local with (p := retval).
  - lia.
  - lia.
  - lia.
  - exact Hpart4.
  - eapply range_nondecreasing_ext_local with (l := final_l_2).
    + lia.
    + intros k Hk. apply (proj2 (proj1 (same_outside_range_unfold _ _ _ _) PreH3)); [lia | left; lia].
    + exact PreH9.
  - exact PreH4.
Qed.

Lemma proof_of_quicksort_range_return_wit_1_split_goal_2 : quicksort_range_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply (same_outside_range_trans l final_l final_l_3 left right); [exact PreH15 |].
  apply (same_outside_range_trans final_l final_l_2 final_l_3 left right).
  - apply (same_outside_range_weaken final_l final_l_2 left (retval - 1) left right); [lia | lia | exact PreH8].
  - apply (same_outside_range_weaken final_l_2 final_l_3 (retval + 1) right left right); [lia | lia | exact PreH3].
Qed.

Lemma proof_of_quicksort_range_return_wit_1_split_goal_3 : quicksort_range_return_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply Permutation_trans; [exact PreH14 |].
  eapply Permutation_trans; [exact PreH7 | exact PreH2].
Qed.

Lemma proof_of_quicksort_range_return_wit_1 : quicksort_range_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_quicksort_range_return_wit_1_split_goal_1.
  - Goal_apply proof_of_quicksort_range_return_wit_1_split_goal_2.
  - Goal_apply proof_of_quicksort_range_return_wit_1_split_goal_3.
Qed.

Lemma proof_of_quicksort_range_return_wit_2_split_goal_1 : quicksort_range_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hpart3 : partitioned_at final_l_2 left right retval).
  { eapply partitioned_at_preserved_by_right_local; eauto; lia. }
  eapply quicksort_partition_combine_right_only_local with (p := retval).
  - lia.
  - lia.
  - lia.
  - exact Hpart3.
  - exact PreH4.
Qed.

Lemma proof_of_quicksort_range_return_wit_2_split_goal_2 : quicksort_range_return_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply (same_outside_range_trans l final_l final_l_2 left right); [exact PreH11 |].
  apply (same_outside_range_weaken final_l final_l_2 (retval + 1) right left right); [lia | lia | exact PreH3].
Qed.

Lemma proof_of_quicksort_range_return_wit_2_split_goal_3 : quicksort_range_return_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply Permutation_trans; [exact PreH10 | exact PreH2].
Qed.

Lemma proof_of_quicksort_range_return_wit_2 : quicksort_range_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_quicksort_range_return_wit_2_split_goal_1.
  - Goal_apply proof_of_quicksort_range_return_wit_2_split_goal_2.
  - Goal_apply proof_of_quicksort_range_return_wit_2_split_goal_3.
Qed.

Lemma proof_of_quicksort_range_return_wit_3_split_goal_1 : quicksort_range_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hpart3 : partitioned_at final_l_2 left right retval).
  { eapply partitioned_at_preserved_by_left_local; eauto; lia. }
  eapply quicksort_partition_combine_left_only_local with (p := retval).
  - lia.
  - lia.
  - lia.
  - exact Hpart3.
  - exact PreH5.
Qed.

Lemma proof_of_quicksort_range_return_wit_3_split_goal_2 : quicksort_range_return_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply (same_outside_range_trans l final_l final_l_2 left right); [exact PreH11 |].
  apply (same_outside_range_weaken final_l final_l_2 left (retval - 1) left right); [lia | lia | exact PreH4].
Qed.

Lemma proof_of_quicksort_range_return_wit_3_split_goal_3 : quicksort_range_return_wit_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply Permutation_trans; [exact PreH10 | exact PreH3].
Qed.

Lemma proof_of_quicksort_range_return_wit_3 : quicksort_range_return_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_quicksort_range_return_wit_3_split_goal_1.
  - Goal_apply proof_of_quicksort_range_return_wit_3_split_goal_2.
  - Goal_apply proof_of_quicksort_range_return_wit_3_split_goal_3.
Qed.

Lemma proof_of_quicksort_range_return_wit_4_split_goal_1 : quicksort_range_return_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold range_nondecreasing. intros i j Hi Hij Hj.
  assert (i = j) by lia. subst j. lia.
Qed.

Lemma proof_of_quicksort_range_return_wit_4_split_goal_2 : quicksort_range_return_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply same_outside_range_refl.
Qed.

Lemma proof_of_quicksort_range_return_wit_4_split_goal_3 : quicksort_range_return_wit_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: apply Permutation_refl.
Qed.

Lemma proof_of_quicksort_range_return_wit_4 : quicksort_range_return_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_quicksort_range_return_wit_4_split_goal_1.
  - Goal_apply proof_of_quicksort_range_return_wit_4_split_goal_2.
  - Goal_apply proof_of_quicksort_range_return_wit_4_split_goal_3.
Qed.

Lemma proof_of_quicksort_return_wit_1_split_goal_1 : quicksort_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply range_nondecreasing_full_to_increasing.
  rewrite PreH1. exact PreH4.
Qed.

Lemma proof_of_quicksort_return_wit_1 : quicksort_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_quicksort_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_safety_wit_7_split_goal_1 : minimum_waiting_with_workspace_safety_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  pose proof (arrival_prefix_bounds__prefix_safety ordered sums n i i
    PreH2 ltac:(lia) ltac:(lia) PreH10 PreH14 PreH15) as Hsum.
  pose proof (PreH14 i ltac:(lia)) as Hvalue.
  replace (i - 0) with i by lia.
  lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_safety_wit_7_split_goal_2 : minimum_waiting_with_workspace_safety_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  pose proof (arrival_prefix_bounds__prefix_safety ordered sums n i i
    PreH2 ltac:(lia) ltac:(lia) PreH10 PreH14 PreH15) as Hsum.
  pose proof (PreH14 i ltac:(lia)) as Hvalue.
  replace (i - 0) with i by lia.
  lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_safety_wit_7 : minimum_waiting_with_workspace_safety_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_minimum_waiting_with_workspace_safety_wit_7_split_goal_1 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums generated i count).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_safety_wit_7_split_goal_2 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums generated i count).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_safety_wit_9_split_goal_1 : minimum_waiting_with_workspace_safety_wit_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  pose proof (PreH19 i ltac:(lia)) as Hvalue.
  lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_safety_wit_9_split_goal_2 : minimum_waiting_with_workspace_safety_wit_9_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  pose proof (PreH19 i ltac:(lia)) as Hvalue.
  lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_safety_wit_9 : minimum_waiting_with_workspace_safety_wit_9.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_minimum_waiting_with_workspace_safety_wit_9_split_goal_1 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums generated i count delay).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_safety_wit_9_split_goal_2 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums generated i count delay).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_1 : minimum_waiting_with_workspace_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists final_l (0 :: nil) (@nil Z).
  split_pure_spatial.
  - sep_apply_l_atomic (Int64Array.seg_single prefix_sum 0 0).
    sep_apply_l_atomic (IntArray.undef_full_to_undef_seg times (n * duration)).
    rewrite (IntArray.seg_empty times 0 0).
    replace (0 + 1) with 1 by lia.
    repeat progress cancel.
    all: split_pure_spatial.
    all: try solve [repeat progress cancel].
    all: dump_pre_spatial; reflexivity.
  - split_pures; dump_pre_spatial; try assumption; try reflexivity; try nia.
    + eapply (ordered_bounds__candidate_prefix arrivals final_l n); eauto.
    + unfold ArrivalPrefixSums. intros students Hstudents.
      assert (students = 0) by lia. subst students. reflexivity.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_2 : minimum_waiting_with_workspace_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (i - 0) with i by lia.
  Exists ordered (app sums (cons (Znth i sums 0 + Znth i ordered 0) (@nil Z))) generated.
  replace (i + 1 + 1) with (i + 2) by lia.
  split_pure_spatial.
  - repeat rewrite Z.mul_0_l. repeat rewrite Z.add_0_r.
    sepcon_right_assoc.
    repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try reflexivity; try nia.
    all: try (rewrite Zlength_app_cons; lia).
    all: try (eapply prefix_sum_append__candidate_prefix; [lia | assumption | assumption]).
    all: rewrite range_empty__candidate_prefix, app_nil_r; assumption.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_3_split_goal_1 : minimum_waiting_with_workspace_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: nia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_3_split_goal_2 : minimum_waiting_with_workspace_entail_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite range_append__candidate_prefix by lia.
  rewrite app_assoc, <- PreH21, Zlength_app_cons. lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_3_split_goal_3 : minimum_waiting_with_workspace_entail_wit_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite range_append__candidate_prefix by lia.
  rewrite app_assoc, <- PreH21. reflexivity.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_3 : minimum_waiting_with_workspace_entail_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_minimum_waiting_with_workspace_entail_wit_3_split_goal_1.
  - Goal_apply proof_of_minimum_waiting_with_workspace_entail_wit_3_split_goal_2.
  - Goal_apply proof_of_minimum_waiting_with_workspace_entail_wit_3_split_goal_3.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_4 : minimum_waiting_with_workspace_entail_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Edelay : delay = duration) by lia. subst delay.
  Exists ordered sums generated.
  replace (i + 1 + 1) with (i + 2) by lia.
  split_pure_spatial.
  - repeat rewrite Z.mul_0_l. repeat rewrite Z.add_0_r.
    sepcon_right_assoc.
    repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try reflexivity; try nia.
    all: rewrite departure_candidates_append__candidate_prefix by lia; assumption.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_5 : minimum_waiting_with_workspace_entail_wit_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Ei : i = n) by lia. subst i.
  rewrite sublist_self in PreH16 by lia.
  assert (Hcapacity : n * duration <= 500 * 100)
    by (apply Z.mul_le_mono_nonneg; lia).
  assert (Hpositive : 1 * 1 <= n * duration)
    by (apply Z.mul_le_mono_nonneg; lia).
  sep_apply_l_atomic (IntArray.seg_to_full times 0 count generated).
  replace (count - 0) with count by lia.
  repeat rewrite Z.mul_0_l. repeat rewrite Z.add_0_r.
  Exists ordered sums generated.
  split_pure_spatial.
  - repeat rewrite Z.mul_0_l. repeat rewrite Z.add_0_r.
    sepcon_right_assoc.
    repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try reflexivity; nia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_6 : minimum_waiting_with_workspace_entail_wit_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists ordered sums final_l final_l.
  split_pure_spatial.
  - rewrite Int64Array.undef_seg_empty.
    replace count with (n * duration) by lia.
    rewrite IntArray.undef_seg_empty.
    sepcon_assoc_change. repeat progress cancel.
  - split_pures; dump_pre_spatial.
    all: try assumption; try lia.
    all: try (intros; repeat rewrite Zsublist_nil by lia; simpl; tauto).
    all: try (rewrite Zsublist_nil by lia; constructor).
    all: try (rewrite <- PreH18; exact PreH2).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_7_1 : minimum_waiting_with_workspace_entail_wit_7_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  Hm : forall x, In x (sublist 0 ?u ?c) <-> In x (sublist 0 ?i ?sorted),
  Ht : sublist ?i ?n ?c = sublist ?i ?n ?sorted |- _ =>
    pose proof (sorted_dedup_step__candidate_dedup sorted c u i n
      ltac:(eauto) ltac:(eauto) ltac:(lia) ltac:(lia)
      ltac:(eauto) ltac:(eauto) ltac:(eauto) Hm Ht ltac:(eauto)
      ltac:(first [left; lia | right; eauto]))
      as [Hnew_nd [Hnew_inc [Hnew_mem [Hnew_suffix Hnew_last]]]];
    Exists ordered sums sorted (replace_Znth u (Znth i c 0) c)
  end.
  split_pure_spatial.
  - rewrite Int64Array.undef_seg_empty.
    replace count with (n * duration) by lia.
    rewrite IntArray.undef_seg_empty.
    sepcon_assoc_change. repeat progress cancel.
  - split_pures; dump_pre_spatial.
    all: try assumption; try lia.
    all: try (rewrite Zlength_replace_Znth; assumption).
    all: try (intros; repeat match goal with |- context[?k + 1 - 1] => replace (k+1-1) with k by lia end; assumption).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_7_2 : minimum_waiting_with_workspace_entail_wit_7_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  Hm : forall x, In x (sublist 0 ?u ?c) <-> In x (sublist 0 ?i ?sorted),
  Ht : sublist ?i ?n ?c = sublist ?i ?n ?sorted |- _ =>
    pose proof (sorted_dedup_step__candidate_dedup sorted c u i n
      ltac:(eauto) ltac:(eauto) ltac:(lia) ltac:(lia)
      ltac:(eauto) ltac:(eauto) ltac:(eauto) Hm Ht ltac:(eauto)
      ltac:(first [left; lia | right; eauto]))
      as [Hnew_nd [Hnew_inc [Hnew_mem [Hnew_suffix Hnew_last]]]];
    Exists ordered sums sorted (replace_Znth u (Znth i c 0) c)
  end.
  split_pure_spatial.
  - rewrite Int64Array.undef_seg_empty.
    replace count with (n * duration) by lia.
    rewrite IntArray.undef_seg_empty.
    sepcon_assoc_change. repeat progress cancel.
  - split_pures; dump_pre_spatial.
    all: try assumption; try lia.
    all: try (rewrite Zlength_replace_Znth; assumption).
    all: try (intros; repeat match goal with |- context[?k + 1 - 1] => replace (k+1-1) with k by lia end; assumption).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_7_3 : minimum_waiting_with_workspace_entail_wit_7_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  Hm : forall x, In x (sublist 0 ?u ?c) <-> In x (sublist 0 ?i ?sorted),
  Ht : sublist ?i ?n ?c = sublist ?i ?n ?sorted |- _ =>
    pose proof (sorted_dedup_duplicate__candidate_dedup sorted c u i n
      ltac:(eauto) ltac:(eauto) ltac:(lia) ltac:(lia) Hm Ht
      ltac:(eauto; lia) ltac:(eauto)) as [Hnew_mem [Hnew_suffix Hnew_last]];
    Exists ordered sums sorted c
  end.
  split_pure_spatial.
  - rewrite Int64Array.undef_seg_empty.
    replace count with (n * duration) by lia.
    rewrite IntArray.undef_seg_empty.
    sepcon_assoc_change. repeat progress cancel.
  - split_pures; dump_pre_spatial.
    all: try assumption; try lia.
    all: try (intros; repeat match goal with |- context[?k + 1 - 1] => replace (k+1-1) with k by lia end; assumption).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_8 : minimum_waiting_with_workspace_entail_wit_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (dedup_exit__candidate_dedup ordered sorted_times current_times
    duration n count unique i
    ltac:(eauto) ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(eauto) ltac:(eauto) ltac:(lia) ltac:(lia)
    ltac:(eauto) ltac:(eauto) ltac:(eauto)) as [Hpositive [Hcoverage Hcandidate_bounds]].
  assert (Hnonnegative : Forall (fun x => 0 <= x) ordered).
  { assert (HB : forall k, 0 <= k < n -> 0 <= Znth k ordered 0 <= 4000000) by eauto.
    apply (proj2 (AUXLib.MonotonicList.Forall_Znth (fun x => 0 <= x) 0 ordered)).
    intros k Hk. exact (proj1 (HB k ltac:(lia))). }
  pose proof (students_before_zero__candidate_dedup ordered Hnonnegative) as Hbefore.
  Exists ordered sums current_times (@nil Z) (@nil Z) (@cons Z 0 (@nil Z)) (@cons Z 0 (@nil Z)).
  split_pure_spatial.
  - rewrite Int64Array.undef_seg_empty.
    replace count with (n * duration) by lia.
    rewrite IntArray.undef_seg_empty.
    sepcon_assoc_change.
    pose proof (Int64Array.seg_single hull_slope 0 0) as HSlope.
    cbn [Z.add] in HSlope.
    sep_apply_r_atomic HSlope.
    pose proof (Int64Array.seg_single hull_intercept 0 0) as HIntercept.
    cbn [Z.add] in HIntercept.
    sep_apply_r_atomic HIntercept.
    rewrite Int64Array.seg_empty, IntArray.seg_empty.
    repeat progress cancel.
    asrt_simpl.
    split_pure_spatial.
    + sep_apply_l_atomic (Int64Array.undef_full_to_undef_seg dp (n * duration)).
      cancel (Int64Array.undef_seg dp 0 (n * duration)).
      sep_apply_l_atomic (IntArray.undef_full_to_undef_seg served (n * duration)).
      cancel (IntArray.undef_seg served 0 (n * duration)).
    + split_pures; dump_pre_spatial; reflexivity.
  - split_pures; dump_pre_spatial.
    all: try assumption; try lia; try nia; try reflexivity.
    all: try (unfold DepartureEventsCover; exact Hcoverage).
    all: try (unfold DepartureTable; intros event Hevent; lia).
    all: try apply best_empty__candidate_dedup.
    all: try (rewrite Zsublist_nil by lia; cbn [last]; rewrite Hbefore; reflexivity).
    all: try (intros event Hevent; lia).
    all: try (rewrite Zsublist_nil by lia; cbn [last]; apply sentinel_hull__candidate_dedup).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_9 : minimum_waiting_with_workspace_entail_wit_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hcurrent : 0 <= Znth i event_storage 0 <= 4000099).
  { apply PreH24. lia. }
  assert (Hfloor : last (sublist 0 i event_storage) (-1) <= Znth i event_storage 0).
  { eapply (previous_event_le__event_entry event_storage unique i); eauto; lia. }
  assert (Hdone : forall done_event, 0 <= done_event < i ->
    ((1 <= Znth done_event boarded 0 <= n /\
       0 <= Znth done_event costs 0) /\
       Znth done_event costs 0 <= 2000049500)).
  { intros done_event Hdone_event.
    pose proof (departure_bounds__event_entry ordered duration event_storage
      costs boarded i PreH26 done_event Hdone_event) as Hbounds.
    rewrite PreH2 in Hbounds. tauto. }
  assert (Heligible : forall event, 0 <= event < eligible ->
    Znth event event_storage 0 <= Znth i event_storage 0 - duration).
  { intros event Hevent. pose proof (PreH41 event Hevent). lia. }
  assert (Hhull : HullEnvelope costs boarded sums slopes intercepts
    (@nil Z) (@nil Z) eligible head tail (Znth i event_storage 0)).
  { exact (restrict_hull_floor__event_entry costs boarded sums slopes intercepts
      (@nil Z) (@nil Z) eligible head tail
      (last (sublist 0 i event_storage) (-1)) (Znth i event_storage 0) Hfloor PreH42). }
  destruct (Z.eq_dec eligible i) as [Hequal|Hdifferent].
  - Left. Exists ordered sums event_storage costs boarded slopes intercepts.
    split_pure_spatial.
    + replace (n * duration) with count by lia.
      rewrite Int64Array.undef_seg_empty, IntArray.undef_seg_empty.
      cancel (IntArray.full arrival n ordered).
      repeat progress cancel; try solve [cancel emp].
    + split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia; eauto.
  - assert (Hboarded : 0 <= Znth (eligible - 0) boarded 0 <= n).
    { pose proof (Hdone eligible ltac:(lia)) as Hbounds.
      replace (eligible - 0) with eligible by lia. lia. }
    Right. Exists ordered sums event_storage costs boarded slopes intercepts.
    split_pure_spatial.
    + replace (n * duration) with count by lia.
      rewrite Int64Array.undef_seg_empty, IntArray.undef_seg_empty.
      cancel (IntArray.full arrival n ordered).
      repeat progress cancel; try solve [cancel emp].
    + split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia; eauto.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_10_1 : minimum_waiting_with_workspace_entail_wit_10_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: replace (eligible - 0) with eligible in * by lia.
  all: replace (tail - 1 - 0) with (tail - 1) in * by lia.
  all: rewrite Z.sub_0_r in PreH1.
  all: assert (Hnonnegative : Forall (fun a => 0 <= a) ordered).
  all: try solve [apply nonnegative_list_from_indices__hull_insertion;
    intros j Hj; specialize (PreH24 j ltac:(lia)); lia].
  all: assert (Hprefix : ArrivalPrefixSums ordered sums (Zlength ordered))
    by (rewrite PreH6; exact PreH29).
  all: pose proof (coefficient_bound__hull_insertion ordered sums event_storage
    costs boarded duration i eligible PreH23 ltac:(lia) Hprefix PreH30
    ltac:(lia) ltac:(apply PreH28; lia)) as Hupper.
  all: pose proof (prefix_nonnegative__hull_insertion ordered (Znth eligible boarded 0)
    Hnonnegative) as Hsum.
  all: pose proof (PreH29 (Znth eligible boarded 0) ltac:(lia)) as Hsumvalue.
  all: pose proof (PreH48 eligible ltac:(lia)) as Hcost.
  all: assert (Hnew : HullEnvelope costs boarded sums
    (sublist 0 (tail - 1) slopes) (sublist 0 (tail - 1) intercepts)
    (- Znth eligible boarded 0 :: List.nil)
    (Znth eligible costs 0 + Znth (Znth eligible boarded 0) sums 0 :: List.nil)
    (eligible + 1) head (tail - 1) time).
  all: try solve [eapply (equal_slope_replacement__hull_insertion costs boarded sums
    slopes intercepts eligible head tail time (- Znth eligible boarded 0)
    (Znth eligible costs 0 + Znth (Znth eligible boarded 0) sums 0));
    try assumption; try reflexivity; lia].
  all: assert (Hserved : forall ev, 0 <= ev < eligible + 1 ->
    Znth ev event_storage 0 <= time - duration).
  all: try solve [intros ev Hev; destruct (Z.eq_dec ev eligible) as [->|Hne];
    [exact PreH4 | apply PreH51; lia]].
  all: pose proof PreH52 as Henvcopy.
  all: unfold HullEnvelope in Henvcopy.
  all: destruct Henvcopy as (_ & Hs & Hb & Hrest).
  all: assert (Hlinebounds : forall j, 0 <= j < tail - 1 ->
    (-500 <= Znth j (sublist 0 (tail - 1) slopes) 0 <= 0 /\
       0 <= Znth j (sublist 0 (tail - 1) intercepts) 0) /\
       Znth j (sublist 0 (tail - 1) intercepts) 0 <= 4000000000).
  all: try solve [intros j Hj; rewrite !Znth_sublist0 by lia;
    pose proof (forall_index__hull_insertion (fun s => -500 <= s <= 0)
      slopes j 0 Hs ltac:(lia)) as Hsj;
    pose proof (forall_index__hull_insertion (fun c => 0 <= c <= 4000000000)
      intercepts j 0 Hb ltac:(lia)) as Hbj;
    cbv beta in Hsj, Hbj; tauto].
  all: Exists ordered sums event_storage costs boarded (sublist 0 (tail - 1) slopes) (sublist 0 (tail - 1) intercepts).
  all: split_pure_spatial.
  all: try solve [
    rewrite PreH17;
    rewrite IntArray.undef_seg_empty, Int64Array.undef_seg_empty;
    sep_apply_l_atomic (Int64Array.seg_split_to_seg hull_slope 0
      (tail - 1) tail slopes ltac:(lia));
    repeat rewrite Z.sub_0_r;
    sep_apply_l_atomic (Int64Array.seg_to_undef_seg hull_slope
      (tail - 1) tail (sublist (tail - 1) tail slopes));
    sep_apply_l_atomic (Int64Array.undef_seg_merge_to_undef_seg hull_slope
      (tail - 1) tail (n * duration + 1) ltac:(lia));
    sep_apply_l_atomic (Int64Array.seg_split_to_seg hull_intercept 0
      (tail - 1) tail intercepts ltac:(lia));
    repeat rewrite Z.sub_0_r;
    sep_apply_l_atomic (Int64Array.seg_to_undef_seg hull_intercept
      (tail - 1) tail (sublist (tail - 1) tail intercepts));
    sep_apply_l_atomic (Int64Array.undef_seg_merge_to_undef_seg hull_intercept
      (tail - 1) tail (n * duration + 1) ltac:(lia)); cancel].
  all: split_pures.
  all: dump_pre_spatial.
  all: try assumption.
  all: try lia.
  all: try (rewrite Zlength_sublist0 by lia; lia).
  all: repeat rewrite Z.sub_0_r.
  all: replace (eligible + 1 - 1) with eligible by lia.
  all: try assumption.
  all: try lia.
  all: try solve [unfold HullCoefficientsBounded; intros j Hj; pose proof (Hlinebounds j Hj); tauto].
  all: reflexivity.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_10_2_split_goal_1 : minimum_waiting_with_workspace_entail_wit_10_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: replace (eligible - 0) with eligible in * by lia.
  all: replace (tail - 1 - 0) with (tail - 1) in * by lia.
  all: rewrite Z.sub_0_r.
  all: assert (Hnonnegative : Forall (fun a => 0 <= a) ordered).
  all: try solve [apply nonnegative_list_from_indices__hull_insertion;
    intros j Hj; specialize (PreH23 j ltac:(lia)); lia].
  all: assert (Hprefix : ArrivalPrefixSums ordered sums (Zlength ordered))
    by (rewrite PreH5; exact PreH28).
  all: pose proof (table_prior_bounds__hull_insertion ordered sums event_storage
    costs boarded duration i unique eligible Hnonnegative Hprefix PreH29
    ltac:(lia) ltac:(lia) PreH25) as Hpriorbounds.
  all: pose proof (envelope_last_slope_bound__hull_insertion costs boarded sums
    slopes intercepts eligible head tail time (Znth eligible boarded 0)
    ltac:(lia) ltac:(lia) ltac:(lia) PreH10 PreH11 Hpriorbounds PreH51) as Hslopebound.
  all: assert (Hstrict : - Znth eligible boarded 0 < Znth (tail - 1) slopes 0) by lia.
  all: assert (Hlength : Zlength (sublist head tail slopes) = tail - head)
    by (rewrite Zlength_sublist by lia; reflexivity).
  all: assert (Hne : sublist head tail slopes <> List.nil)
    by (intro Heq; rewrite Heq, Zlength_nil in Hlength; lia).
  all: assert (Hneworder : strict_decreasing
    (sublist head tail slopes ++ (- Znth eligible boarded 0 :: List.nil))).
  all: try solve [apply strict_decreasing_append__hull_insertion; [exact Hne | |];
    [unfold HullEnvelope in PreH51; decompose [and] PreH51;
      match goal with H : strict_decreasing (_ ++ List.nil) |- _ =>
        rewrite app_nil_r in H; exact H end |
      rewrite (last_as_index__hull_insertion _ Hne), Hlength;
      rewrite Znth_sublist by lia;
      replace (tail - head - 1 + head) with (tail - 1) by lia; exact Hstrict]].
  all: pose proof (coefficient_bound__hull_insertion ordered sums event_storage costs
    boarded duration i eligible PreH22 ltac:(lia) Hprefix PreH29 ltac:(lia)
    ltac:(apply PreH27; lia)) as Hupper.
  all: pose proof (prefix_nonnegative__hull_insertion ordered (Znth eligible boarded 0)
    Hnonnegative) as Hsum.
  all: pose proof (PreH28 (Znth eligible boarded 0) ltac:(lia)) as Hsumvalue.
  all: pose proof (PreH47 eligible ltac:(lia)) as Hcost.
  all: eapply (eligible_envelope_extension__hull_insertion costs boarded sums slopes
    intercepts eligible head tail time (- Znth eligible boarded 0)
    (Znth eligible costs 0 + Znth (Znth eligible boarded 0) sums 0));
    try assumption; try reflexivity; lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_10_2_split_goal_2 : minimum_waiting_with_workspace_entail_wit_10_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold HullCoefficientsBounded.
  all: try intros line_index Hindex.
  all: unfold HullEnvelope in PreH51.
  all: destruct PreH51 as [_ [Hs [Hb Hrest]]].
  all: pose proof (forall_index__hull_insertion (fun s => -500 <= s <= 0)
    slopes line_index 0 Hs ltac:(lia)) as Hslope.
  all: pose proof (forall_index__hull_insertion (fun b => 0 <= b <= 4000000000)
    intercepts line_index 0 Hb ltac:(lia)) as Hintercept.
  all: cbn beta in Hslope, Hintercept.
  all: tauto.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_10_2_split_goal_3 : minimum_waiting_with_workspace_entail_wit_10_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: replace (eligible - 0) with eligible by lia.
  all: replace (eligible + 1 - 1) with eligible by lia.
  all: rewrite Z.sub_0_r; reflexivity.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_10_2_split_goal_4 : minimum_waiting_with_workspace_entail_wit_10_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: replace (eligible - 0) with eligible by lia.
  all: replace (eligible + 1 - 1) with eligible by lia.
  all: reflexivity.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_10_2_split_goal_5 : minimum_waiting_with_workspace_entail_wit_10_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: replace (eligible - 0) with eligible in * by lia.
  all: rewrite Z.sub_0_r.
  all: eapply (coefficient_bound__hull_insertion ordered sums event_storage
    costs boarded duration i eligible).
  all: try assumption.
  all: try lia.
  all: try (rewrite PreH5; exact PreH28).
  all: apply PreH27; lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_10_2_split_goal_6 : minimum_waiting_with_workspace_entail_wit_10_2_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: replace (eligible - 0) with eligible in * by lia.
  all: rewrite Z.sub_0_r.
  all: pose proof (nonnegative_list_from_indices__hull_insertion ordered
    ltac:(intros j Hj; specialize (PreH23 j ltac:(lia)); lia)) as Hnonnegative.
  all: pose proof (prefix_nonnegative__hull_insertion ordered
    (Znth eligible boarded 0) Hnonnegative) as Hsum.
  all: unfold ArrivalPrefixSums in PreH28.
  all: specialize (PreH28 (Znth eligible boarded 0) ltac:(lia)).
  all: specialize (PreH47 eligible ltac:(lia)).
  all: lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_10_2_split_goal_spatial : minimum_waiting_with_workspace_entail_wit_10_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: replace (n * duration) with count by lia.
  all: rewrite IntArray.undef_seg_empty.
  all: cancel emp.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_10_2 : minimum_waiting_with_workspace_entail_wit_10_2.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_10_2_split_goal_spatial arrivals n duration times ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_10_2_split_goal_1 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_10_2_split_goal_2 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_10_2_split_goal_3 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_10_2_split_goal_4 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_10_2_split_goal_5 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_10_2_split_goal_6 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_13 : minimum_waiting_with_workspace_entail_wit_13.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold HullCoefficientsBounded in *.
  all: assert (Hpruned:HullEnvelope costs boarded sums
    (sublist 0 (tail-1) slopes) (sublist 0 (tail-1) intercepts)
    (cons line_slope (@nil Z)) (cons line_intercept (@nil Z)) eligible head (tail-1) time).
  all: try solve [eapply tail_prune__hull_tail;
    [exact PreH10|exact PreH11|lia|lia|
     replace (tail-1-0) with (tail-1) in PreH3 by lia;
     replace (tail-2-0) with (tail-2) in PreH3 by lia; exact PreH3|exact PreH56]].
  all: Exists ordered sums event_storage costs boarded (sublist 0 (tail-1) slopes) (sublist 0 (tail-1) intercepts).
  all: split_pure_spatial.
  - sep_apply_l_atomic (Int64Array.seg_split_to_seg
      hull_intercept 0 (tail-1) tail intercepts ltac:(lia)).
    sep_apply_l_atomic (Int64Array.seg_split_to_seg
      hull_slope 0 (tail-1) tail slopes ltac:(lia)).
    replace (tail-1-0) with (tail-1) by lia.
    replace (tail-0) with tail by lia.
    sep_apply_l_atomic (Int64Array.seg_to_undef_seg
      hull_intercept (tail-1) tail (sublist (tail-1) tail intercepts)).
    sep_apply_l_atomic (Int64Array.seg_to_undef_seg
      hull_slope (tail-1) tail (sublist (tail-1) tail slopes)).
    sep_apply_l_atomic (Int64Array.undef_seg_merge_to_undef_seg
      hull_intercept (tail-1) tail (n * duration + 1) ltac:(lia)).
    sep_apply_l_atomic (Int64Array.undef_seg_merge_to_undef_seg
      hull_slope (tail-1) tail (n * duration + 1) ltac:(lia)).
    replace (n * duration) with count by lia.
    rewrite Int64Array.undef_seg_empty, IntArray.undef_seg_empty.
    repeat progress cancel.
  - split_pures.
    all: dump_pre_spatial.
    all: try assumption.
    all: try lia.
    all: try solve [rewrite Zlength_sublist0 by lia;lia].
    all: try solve [intros line_index Hli;
      rewrite !Znth_sublist0 by lia; apply PreH55;lia].
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_14_1 : minimum_waiting_with_workspace_entail_wit_14_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold HullCoefficientsBounded in *.
  all: assert (Hstored:HullEnvelope costs boarded sums
    (slopes++(cons line_slope (@nil Z))) (intercepts++(cons line_intercept (@nil Z)))
    (@nil Z) (@nil Z) eligible head (tail+1) time).
  all: try solve [eapply pending_line_store__hull_tail; [exact PreH7|exact PreH8|lia|left; exact PreH1|exact PreH53]].
  all: assert (Hdone:forall ev,0<=ev<i ->
    (1<=Znth ev boarded 0<=n /\ 0<=Znth ev costs 0) /\
      Znth ev costs 0<=2000049500).
  all: try solve [intros ev Hev; pose proof (PreH26 ev Hev) as HH; rewrite PreH2 in HH; tauto].
  all: destruct (Z.eq_dec eligible i) as [Heq|Hneq].
  - Left.
    Exists ordered sums event_storage costs boarded (slopes++(cons line_slope (@nil Z))) (intercepts++(cons line_intercept (@nil Z))).
    split_pure_spatial.
    + replace (n * duration) with count by lia.
      rewrite Int64Array.undef_seg_empty, IntArray.undef_seg_empty.
      repeat progress cancel.
      cancel (IntArray.full arrival n ordered).
      cancel (Int64Array.seg prefix_sum 0 (n + 1) sums).
      cancel (IntArray.full times count event_storage).
      repeat progress cancel emp; cancel.
    + split_pures.
      all: dump_pre_spatial.
      all: try assumption.
      all: try lia.
      all: try solve [rewrite Zlength_app,Zlength_cons,Zlength_nil;lia].
  - Right.
    Exists ordered sums event_storage costs boarded (slopes++(cons line_slope (@nil Z))) (intercepts++(cons line_intercept (@nil Z))).
    split_pure_spatial.
    + replace (n * duration) with count by lia.
      rewrite Int64Array.undef_seg_empty, IntArray.undef_seg_empty.
      repeat progress cancel.
      cancel (IntArray.full arrival n ordered).
      cancel (Int64Array.seg prefix_sum 0 (n + 1) sums).
      cancel (IntArray.full times count event_storage).
      repeat progress cancel emp; cancel.
    + split_pures.
      all: dump_pre_spatial.
      all: try assumption.
      all: try lia.
      all: try solve [rewrite Zlength_app,Zlength_cons,Zlength_nil;lia].
      all: try solve [replace (eligible-0) with eligible by lia; pose proof (PreH26 eligible ltac:(lia)) as HH; rewrite PreH2 in HH; destruct HH as [_ [Hbounds _]]; lia].
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_14_2 : minimum_waiting_with_workspace_entail_wit_14_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold HullCoefficientsBounded in *.
  all: assert (Hstored:HullEnvelope costs boarded sums
    (slopes++(cons line_slope (@nil Z))) (intercepts++(cons line_intercept (@nil Z)))
    (@nil Z) (@nil Z) eligible head (tail+1) time).
  all: try solve [eapply pending_line_store__hull_tail; [exact PreH10|exact PreH11|lia|right; replace (tail-1-0) with (tail-1) in PreH3 by lia; replace (tail-2-0) with (tail-2) in PreH3 by lia; exact PreH3|exact PreH56]].
  all: assert (Hdone:forall ev,0<=ev<i ->
    (1<=Znth ev boarded 0<=n /\ 0<=Znth ev costs 0) /\
      Znth ev costs 0<=2000049500).
  all: try solve [intros ev Hev; pose proof (PreH29 ev Hev) as HH; rewrite PreH5 in HH; tauto].
  all: destruct (Z.eq_dec eligible i) as [Heq|Hneq].
  - Left.
    Exists ordered sums event_storage costs boarded (slopes++(cons line_slope (@nil Z))) (intercepts++(cons line_intercept (@nil Z))).
    split_pure_spatial.
    + replace (n * duration) with count by lia.
      rewrite Int64Array.undef_seg_empty, IntArray.undef_seg_empty.
      repeat progress cancel.
      cancel (IntArray.full arrival n ordered).
      cancel (Int64Array.seg prefix_sum 0 (n + 1) sums).
      cancel (IntArray.full times count event_storage).
      repeat progress cancel emp; cancel.
    + split_pures.
      all: dump_pre_spatial.
      all: try assumption.
      all: try lia.
      all: try solve [rewrite Zlength_app,Zlength_cons,Zlength_nil;lia].
  - Right.
    Exists ordered sums event_storage costs boarded (slopes++(cons line_slope (@nil Z))) (intercepts++(cons line_intercept (@nil Z))).
    split_pure_spatial.
    + replace (n * duration) with count by lia.
      rewrite Int64Array.undef_seg_empty, IntArray.undef_seg_empty.
      repeat progress cancel.
      cancel (IntArray.full arrival n ordered).
      cancel (Int64Array.seg prefix_sum 0 (n + 1) sums).
      cancel (IntArray.full times count event_storage).
      repeat progress cancel emp; cancel.
    + split_pures.
      all: dump_pre_spatial.
      all: try assumption.
      all: try lia.
      all: try solve [rewrite Zlength_app,Zlength_cons,Zlength_nil;lia].
      all: try solve [replace (eligible-0) with eligible by lia; pose proof (PreH29 eligible ltac:(lia)) as HH; rewrite PreH5 in HH; destruct HH as [_ [Hbounds _]]; lia].
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_14_3 : minimum_waiting_with_workspace_entail_wit_14_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold HullCoefficientsBounded in *.
  all: replace (eligible - 0) with eligible in * by lia.
  all: replace (tail - 1 - 0) with (tail - 1) in * by lia.
  all: rewrite Z.sub_0_r in PreH1.
  all: assert (Hnext : HullEnvelope costs boarded sums slopes intercepts
    List.nil List.nil (eligible + 1) head tail time).
  all: try solve [eapply (equal_slope_discard__hull_insertion costs boarded sums
    slopes intercepts eligible head tail time); try assumption; lia].
  all: assert (Hserved : forall ev, 0 <= ev < eligible + 1 ->
    Znth ev event_storage 0 <= time - duration).
  all: try solve [intros ev Hev; destruct (Z.eq_dec ev eligible) as [->|Hne];
    [exact PreH4 | apply PreH51; lia]].
  all: destruct (Z.eq_dec (eligible + 1) i) as [Hfinished|Hunfinished]; [Left | Right].
  all: Exists ordered sums event_storage costs boarded slopes intercepts.
  all: split_pure_spatial.
  all: try solve [
    replace (n * duration) with count by lia;
    rewrite Int64Array.undef_seg_empty, IntArray.undef_seg_empty;
    cancel (IntArray.full arrival n ordered);
    cancel (Int64Array.seg prefix_sum 0 (n + 1) sums);
    cancel (IntArray.full times count event_storage);
    cancel (Int64Array.seg dp 0 i costs);
    cancel (Int64Array.undef_seg dp i count);
    cancel (IntArray.seg served 0 i boarded);
    cancel (IntArray.undef_seg served i count);
    cancel (Int64Array.seg hull_slope 0 tail slopes);
    cancel (Int64Array.undef_seg hull_slope tail (count + 1));
    cancel (Int64Array.seg hull_intercept 0 tail intercepts);
    cancel (Int64Array.undef_seg hull_intercept tail (count + 1));
    repeat progress cancel emp; cancel].
  all: split_pures.
  all: dump_pre_spatial.
  all: try assumption.
  all: try lia.
  all: rewrite Z.sub_0_r.
  all: specialize (PreH48 (eligible + 1) ltac:(lia)); lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_15_1_split_goal_1 : minimum_waiting_with_workspace_entail_wit_15_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: eapply (passengers_at_event__event_entry ordered event_storage unique i passengers time); eauto; lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_15_1 : minimum_waiting_with_workspace_entail_wit_15_1.
Proof.
  aggressive_pre_process.
  Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_15_1_split_goal_1 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_15_2_split_goal_1 : minimum_waiting_with_workspace_entail_wit_15_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: eapply (passengers_at_event__event_entry ordered event_storage unique i passengers time); eauto; lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_15_2 : minimum_waiting_with_workspace_entail_wit_15_2.
Proof.
  aggressive_pre_process.
  Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_15_2_split_goal_1 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_15_3_split_goal_1 : minimum_waiting_with_workspace_entail_wit_15_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: eapply (passengers_at_event__event_entry ordered event_storage unique i passengers time); eauto; lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_15_3_split_goal_spatial : minimum_waiting_with_workspace_entail_wit_15_3_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (n * duration) with count by lia.
  rewrite IntArray.undef_seg_empty.
  cancel emp.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_15_3 : minimum_waiting_with_workspace_entail_wit_15_3.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_15_3_split_goal_spatial arrivals n duration times ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_15_3_split_goal_1 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_16_1_split_goal_spatial : minimum_waiting_with_workspace_entail_wit_16_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  match goal with |- _ |-- IntArray.undef_seg ?p ?lo ?hi => replace hi with lo by lia; rewrite IntArray.undef_seg_empty; cancel emp end.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_16_1 : minimum_waiting_with_workspace_entail_wit_16_1.
Proof.
  aggressive_pre_process.
  Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_16_1_split_goal_spatial arrivals n duration times ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_16_2_split_goal_spatial : minimum_waiting_with_workspace_entail_wit_16_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  match goal with |- _ |-- IntArray.undef_seg ?p ?lo ?hi => replace hi with lo by lia; rewrite IntArray.undef_seg_empty; cancel emp end.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_16_2 : minimum_waiting_with_workspace_entail_wit_16_2.
Proof.
  aggressive_pre_process.
  Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_16_2_split_goal_spatial arrivals n duration times ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_17_1_split_goal_1 : minimum_waiting_with_workspace_entail_wit_17_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  all: rewrite app_Znth2 by lia.
  all: replace (i - Zlength boarded) with 0 by lia.
  all: apply Znth0_cons.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_17_1_split_goal_2 : minimum_waiting_with_workspace_entail_wit_17_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  all: apply (sorted_students_by_count__passenger_scan ordered time passengers); try lia; try assumption.
  all: left; lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_17_1_split_goal_3 : minimum_waiting_with_workspace_entail_wit_17_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  all: eapply (proj2 (table_envelope_boarded_append__passenger_scan ordered duration event_storage costs boarded sums slopes intercepts eligible head tail time passengers i ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(assumption))).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_17_1_split_goal_4 : minimum_waiting_with_workspace_entail_wit_17_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  unfold HullCoefficientsBounded; intros line_index Hidx.
  pose proof (line_bounds__passenger_scan costs boarded sums slopes intercepts eligible head tail time line_index ltac:(lia) ltac:(lia) Hidx ltac:(assumption)) as Hb.
  tauto.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_17_1_split_goal_5 : minimum_waiting_with_workspace_entail_wit_17_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  all: assert (Ht : DepartureTable ordered duration event_storage costs (app boarded (cons passengers nil)) i) by (eapply (proj1 (table_envelope_boarded_append__passenger_scan ordered duration event_storage costs boarded sums slopes intercepts eligible head tail time passengers i ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(assumption)))).
  all: unfold DepartureTable in *; intros; apply Ht; lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_17_1_split_goal_6 : minimum_waiting_with_workspace_entail_wit_17_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  all: rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_17_1_split_goal_spatial : minimum_waiting_with_workspace_entail_wit_17_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  match goal with |- _ |-- IntArray.undef_seg ?p ?lo ?hi => replace hi with lo by lia; rewrite IntArray.undef_seg_empty; cancel emp end.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_17_1 : minimum_waiting_with_workspace_entail_wit_17_1.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_17_1_split_goal_spatial arrivals n duration times ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_17_1_split_goal_1 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_17_1_split_goal_2 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_17_1_split_goal_3 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_17_1_split_goal_4 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_17_1_split_goal_5 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_17_1_split_goal_6 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_17_2_split_goal_1 : minimum_waiting_with_workspace_entail_wit_17_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  all: rewrite app_Znth2 by lia.
  all: replace (i - Zlength boarded) with 0 by lia.
  all: apply Znth0_cons.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_17_2_split_goal_2 : minimum_waiting_with_workspace_entail_wit_17_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  all: apply (sorted_students_by_count__passenger_scan ordered time passengers); try lia; try assumption.
  all: left; lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_17_2_split_goal_3 : minimum_waiting_with_workspace_entail_wit_17_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  all: subst eligible.
  all: eapply (proj2 (table_envelope_boarded_append__passenger_scan ordered duration event_storage costs boarded sums slopes intercepts i head tail time passengers i ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(assumption))).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_17_2_split_goal_4 : minimum_waiting_with_workspace_entail_wit_17_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  unfold HullCoefficientsBounded; intros line_index Hidx.
  pose proof (line_bounds__passenger_scan costs boarded sums slopes intercepts eligible head tail time line_index ltac:(lia) ltac:(lia) Hidx ltac:(assumption)) as Hb.
  tauto.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_17_2_split_goal_5 : minimum_waiting_with_workspace_entail_wit_17_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  all: subst eligible.
  all: eapply (proj1 (table_envelope_boarded_append__passenger_scan ordered duration event_storage costs boarded sums slopes intercepts i head tail time passengers i ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(assumption))).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_17_2_split_goal_6 : minimum_waiting_with_workspace_entail_wit_17_2_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_17_2_split_goal_spatial : minimum_waiting_with_workspace_entail_wit_17_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  match goal with |- _ |-- IntArray.undef_seg ?p ?lo ?hi => replace hi with lo by lia; rewrite IntArray.undef_seg_empty; cancel emp end.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_17_2 : minimum_waiting_with_workspace_entail_wit_17_2.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_17_2_split_goal_spatial arrivals n duration times ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_17_2_split_goal_1 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_17_2_split_goal_2 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_17_2_split_goal_3 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_17_2_split_goal_4 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_17_2_split_goal_5 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_17_2_split_goal_6 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_17_3_split_goal_1 : minimum_waiting_with_workspace_entail_wit_17_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  all: rewrite app_Znth2 by lia.
  all: replace (i - Zlength boarded) with 0 by lia.
  all: apply Znth0_cons.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_17_3_split_goal_2 : minimum_waiting_with_workspace_entail_wit_17_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  all: apply (sorted_students_by_count__passenger_scan ordered time passengers); try lia; try assumption.
  all: right; split; lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_17_3_split_goal_3 : minimum_waiting_with_workspace_entail_wit_17_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  all: assert (Hcount : passengers = Zlength (StudentsBy ordered time)) by (apply (sorted_students_by_count__passenger_scan ordered time passengers); try lia; try assumption; right; split; lia).
  all: unfold DepartureEventsCover in * .
  all: assert (Hcand : In time (DepartureCandidates ordered duration)) by (eapply (candidate_at_event__passenger_scan ordered duration); try eassumption; lia).
  all: pose proof (candidate_students_positive__passenger_scan ordered duration time Hcand); lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_17_3_split_goal_4 : minimum_waiting_with_workspace_entail_wit_17_3_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  all: subst eligible.
  all: eapply (proj2 (table_envelope_boarded_append__passenger_scan ordered duration event_storage costs boarded sums slopes intercepts i head tail time passengers i ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(assumption))).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_17_3_split_goal_5 : minimum_waiting_with_workspace_entail_wit_17_3_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  unfold HullCoefficientsBounded; intros line_index Hidx.
  pose proof (line_bounds__passenger_scan costs boarded sums slopes intercepts eligible head tail time line_index ltac:(lia) ltac:(lia) Hidx ltac:(assumption)) as Hb.
  tauto.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_17_3_split_goal_6 : minimum_waiting_with_workspace_entail_wit_17_3_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  all: subst eligible.
  all: eapply (proj1 (table_envelope_boarded_append__passenger_scan ordered duration event_storage costs boarded sums slopes intercepts i head tail time passengers i ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(assumption))).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_17_3_split_goal_7 : minimum_waiting_with_workspace_entail_wit_17_3_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_17_3_split_goal_spatial : minimum_waiting_with_workspace_entail_wit_17_3_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  match goal with |- _ |-- IntArray.undef_seg ?p ?lo ?hi => replace hi with lo by lia; rewrite IntArray.undef_seg_empty; cancel emp end.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_17_3 : minimum_waiting_with_workspace_entail_wit_17_3.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_17_3_split_goal_spatial arrivals n duration times ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_17_3_split_goal_1 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_17_3_split_goal_2 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_17_3_split_goal_3 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_17_3_split_goal_4 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_17_3_split_goal_5 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_17_3_split_goal_6 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_17_3_split_goal_7 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_17_4_split_goal_1 : minimum_waiting_with_workspace_entail_wit_17_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  all: rewrite app_Znth2 by lia.
  all: replace (i - Zlength boarded) with 0 by lia.
  all: apply Znth0_cons.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_17_4_split_goal_2 : minimum_waiting_with_workspace_entail_wit_17_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  all: apply (sorted_students_by_count__passenger_scan ordered time passengers); try lia; try assumption.
  all: right; split; lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_17_4_split_goal_3 : minimum_waiting_with_workspace_entail_wit_17_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  all: assert (Hcount : passengers = Zlength (StudentsBy ordered time)) by (apply (sorted_students_by_count__passenger_scan ordered time passengers); try lia; try assumption; right; split; lia).
  all: unfold DepartureEventsCover in * .
  all: assert (Hcand : In time (DepartureCandidates ordered duration)) by (eapply (candidate_at_event__passenger_scan ordered duration); try eassumption; lia).
  all: pose proof (candidate_students_positive__passenger_scan ordered duration time Hcand); lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_17_4_split_goal_4 : minimum_waiting_with_workspace_entail_wit_17_4_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  all: eapply (proj2 (table_envelope_boarded_append__passenger_scan ordered duration event_storage costs boarded sums slopes intercepts eligible head tail time passengers i ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(assumption))).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_17_4_split_goal_5 : minimum_waiting_with_workspace_entail_wit_17_4_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  unfold HullCoefficientsBounded; intros line_index Hidx.
  pose proof (line_bounds__passenger_scan costs boarded sums slopes intercepts eligible head tail time line_index ltac:(lia) ltac:(lia) Hidx ltac:(assumption)) as Hb.
  tauto.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_17_4_split_goal_6 : minimum_waiting_with_workspace_entail_wit_17_4_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  all: assert (Ht : DepartureTable ordered duration event_storage costs (app boarded (cons passengers nil)) i) by (eapply (proj1 (table_envelope_boarded_append__passenger_scan ordered duration event_storage costs boarded sums slopes intercepts eligible head tail time passengers i ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(assumption)))).
  all: unfold DepartureTable in *; intros; apply Ht; lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_17_4_split_goal_7 : minimum_waiting_with_workspace_entail_wit_17_4_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  all: rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_17_4_split_goal_spatial : minimum_waiting_with_workspace_entail_wit_17_4_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  match goal with |- _ |-- IntArray.undef_seg ?p ?lo ?hi => replace hi with lo by lia; rewrite IntArray.undef_seg_empty; cancel emp end.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_17_4 : minimum_waiting_with_workspace_entail_wit_17_4.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_17_4_split_goal_spatial arrivals n duration times ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_17_4_split_goal_1 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_17_4_split_goal_2 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_17_4_split_goal_3 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_17_4_split_goal_4 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_17_4_split_goal_5 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_17_4_split_goal_6 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_17_4_split_goal_7 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_18_1_split_goal_1 : minimum_waiting_with_workspace_entail_wit_18_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst eligible.
  all: eapply head_dominance_future__hull_head; try eassumption; try lia.
  all: repeat rewrite Z.sub_0_r in *; nia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_18_1_split_goal_spatial : minimum_waiting_with_workspace_entail_wit_18_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace count with (Zlength event_storage) by lia.
  replace (n * duration) with (Zlength event_storage) by lia.
  rewrite IntArray.undef_seg_empty.
  cancel emp.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_18_1 : minimum_waiting_with_workspace_entail_wit_18_1.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_18_1_split_goal_spatial arrivals n duration times ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_18_1_split_goal_1 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_18_2_split_goal_1 : minimum_waiting_with_workspace_entail_wit_18_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: eapply head_dominance_future__hull_head; try eassumption; try lia.
  all: repeat rewrite Z.sub_0_r in *; nia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_18_2_split_goal_spatial : minimum_waiting_with_workspace_entail_wit_18_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace count with (Zlength event_storage) by lia.
  replace (n * duration) with (Zlength event_storage) by lia.
  rewrite IntArray.undef_seg_empty.
  cancel emp.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_18_2 : minimum_waiting_with_workspace_entail_wit_18_2.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_18_2_split_goal_spatial arrivals n duration times ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_18_2_split_goal_1 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_1_split_goal_1 : minimum_waiting_with_workspace_entail_wit_19_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold DepartureEventsCover in *.
  all: try replace eligible with i in * by lia.
  all: rewrite last_prefix__departure_update_a by lia.
  all: eapply hull_cost_append__departure_update_a; eauto; lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_1_split_goal_2 : minimum_waiting_with_workspace_entail_wit_19_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold DepartureEventsCover in *.
  all: rewrite last_prefix__departure_update_a by lia.
  all: match goal with H : forall e : Z, 0 <= e /\ e < ?el -> Znth e ?evs 0 <= ?t - ?d |- Znth ?j ?evs 0 <= ?u - ?d => specialize (H j ltac:(lia)); lia end.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_1_split_goal_3 : minimum_waiting_with_workspace_entail_wit_19_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold DepartureEventsCover in *.
  all: try replace eligible with i in * by lia.
  all: rewrite last_prefix__departure_update_a by lia.
  all: congruence.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_1_split_goal_4 : minimum_waiting_with_workspace_entail_wit_19_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold DepartureEventsCover in *.
  all: try replace eligible with i by lia.
  all: repeat rewrite Z.sub_0_r in *.
  all: rewrite app_Znth2 by lia.
  all: replace (i-Zlength costs) with 0 by lia.
  all: rewrite Znth0_cons.
  all: eapply (complete_computed_nonnegative__departure_update_a ordered
    duration event_storage costs boarded sums n i eligible time retval).
  all: try eassumption; try congruence.
  all: rewrite PreH3.
  all: eapply (hull_query_minimum__departure_update_a costs boarded sums
    slopes intercepts eligible head tail time);
    try eassumption; try lia.
  all: first [left; lia | right; congruence].
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_1_split_goal_5 : minimum_waiting_with_workspace_entail_wit_19_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold DepartureEventsCover in *.
  all: try replace eligible with i by lia.
  all: repeat rewrite Z.sub_0_r in *.
  all: rewrite app_Znth2 by lia.
  all: replace (i-Zlength costs) with 0 by lia.
  all: rewrite Znth0_cons.
  all: assert (Hnonnegative : Forall (fun a : Z => 0 <= a) ordered) by
    (eapply (nonnegative_from_indices__departure_update_a ordered n);
      [eassumption | intros k Hk;
        match goal with
        | Hb : forall j : Z, 0 <= j < ?nn -> 0 <= Znth j ?xs 0 <= 4000000,
          Hr : 0 <= ?kk < ?nn |- 0 <= Znth ?kk ?xs 0 =>
          pose proof (Hb kk Hr) as Hbound; lia end]).
  all: assert (Hfull : StudentsBy ordered time = ordered) by
    (unfold StudentsBy; apply full_filter__departure_update_a;
      change (Zlength (StudentsBy ordered time) = Zlength ordered); congruence).
  all: assert (Hnewminimum : DepartureMinimum ordered duration time
    (time*n-Znth n sums 0+retval)) by
    (eapply (fixed_departure_candidate_recurrence__departure_update_a ordered duration
      event_storage costs boarded sums n i eligible unique time retval);
      try eassumption; try lia; try congruence; try tauto;
      rewrite PreH3;
      eapply (hull_query_minimum__departure_update_a costs boarded sums slopes
        intercepts eligible head tail time); try eassumption; try lia;
      first [left; lia | right; congruence]).
  all: eapply (completed_departure_extension__departure_update_a ordered duration
    event_storage i time answer (time*n-Znth n sums 0+retval)).
  all: try eassumption.
  all: first
    [ solve [rewrite (sublist_split 0 (i+1) i event_storage) by lia;
        rewrite (sublist_single 0 i event_storage) by lia;
        f_equal; congruence]
    | solve [replace passengers with n in PreH1 by lia;
        rewrite app_Znth2 in PreH1 by lia;
        replace (i-Zlength costs) with 0 in PreH1 by lia;
        rewrite Znth0_cons in PreH1; exact PreH1] ].
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_1_split_goal_6 : minimum_waiting_with_workspace_entail_wit_19_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold DepartureEventsCover in *.
  all: try replace eligible with i by lia.
  all: repeat rewrite Z.sub_0_r in *.

  all: assert (Hnonnegative : Forall (fun a : Z => 0 <= a) ordered) by
    (eapply (nonnegative_from_indices__departure_update_a ordered n);
      [eassumption | intros k Hk;
        match goal with
        | Hb : forall j : Z, 0 <= j < ?nn -> 0 <= Znth j ?xs 0 <= 4000000,
          Hr : 0 <= ?kk < ?nn |- 0 <= Znth ?kk ?xs 0 =>
          pose proof (Hb kk Hr) as Hbound; lia end]).
  all: assert (Hfull : StudentsBy ordered time = ordered) by
    (unfold StudentsBy; apply full_filter__departure_update_a;
      change (Zlength (StudentsBy ordered time) = Zlength ordered); congruence).
  all: assert (Hnewminimum : DepartureMinimum ordered duration time
    (time*n-Znth n sums 0+retval)) by
    (eapply (fixed_departure_candidate_recurrence__departure_update_a ordered duration
      event_storage costs boarded sums n i eligible unique time retval);
      try eassumption; try lia; try congruence; try tauto;
      rewrite PreH3;
      eapply (hull_query_minimum__departure_update_a costs boarded sums slopes
        intercepts eligible head tail time); try eassumption; try lia;
      first [left; lia | right; congruence]).
  all: eapply (departure_table_append__departure_update_a ordered duration event_storage
    costs boarded i time (time*n-Znth n sums 0+retval)).
  all: try eassumption; try congruence; try lia.
  all: first
    [ solve [rewrite Hfull; lia]
    | solve [eapply (departure_minimum_numeric__departure_update_a ordered duration time
        (time*n-Znth n sums 0+retval)); eauto; lia] ].
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_1_split_goal_7 : minimum_waiting_with_workspace_entail_wit_19_1_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold DepartureEventsCover in *.
  all: rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_1_split_goal_spatial : minimum_waiting_with_workspace_entail_wit_19_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: replace count with (n * duration) by lia.
  all: rewrite IntArray.undef_seg_empty.
  all: cancel emp.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_1 : minimum_waiting_with_workspace_entail_wit_19_1.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_1_split_goal_spatial arrivals n duration times ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_1_split_goal_1 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_1_split_goal_2 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_1_split_goal_3 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_1_split_goal_4 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_1_split_goal_5 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_1_split_goal_6 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_1_split_goal_7 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_2_split_goal_1 : minimum_waiting_with_workspace_entail_wit_19_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold DepartureEventsCover in *.
  all: try subst eligible.
  all: rewrite last_prefix__departure_update_a by lia.
  all: eapply hull_cost_append__departure_update_a; eauto; lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_2_split_goal_2 : minimum_waiting_with_workspace_entail_wit_19_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold DepartureEventsCover in *.
  all: rewrite last_prefix__departure_update_a by lia.
  all: match goal with H : forall e : Z, 0 <= e /\ e < ?el -> Znth e ?evs 0 <= ?t - ?d |- Znth ?j ?evs 0 <= ?u - ?d => specialize (H j ltac:(lia)); lia end.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_2_split_goal_3 : minimum_waiting_with_workspace_entail_wit_19_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold DepartureEventsCover in *.
  all: try subst eligible.
  all: rewrite last_prefix__departure_update_a by lia.
  all: congruence.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_2_split_goal_4 : minimum_waiting_with_workspace_entail_wit_19_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold DepartureEventsCover in *.
  all: try subst eligible.
  all: repeat rewrite Z.sub_0_r in *.
  all: rewrite app_Znth2 by lia.
  all: replace (i-Zlength costs) with 0 by lia.
  all: rewrite Znth0_cons.
  all: eapply (complete_computed_nonnegative__departure_update_a ordered
    duration event_storage costs boarded sums n i i time retval).
  all: try eassumption; try congruence.
  all: rewrite PreH3.
  all: eapply (hull_query_minimum__departure_update_a costs boarded sums
    slopes intercepts i head tail time);
    try eassumption; try lia.
  all: first [left; lia | right; congruence].
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_2_split_goal_5 : minimum_waiting_with_workspace_entail_wit_19_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold DepartureEventsCover in *.
  all: try subst eligible.
  all: repeat rewrite Z.sub_0_r in *.
  all: rewrite app_Znth2 by lia.
  all: replace (i-Zlength costs) with 0 by lia.
  all: rewrite Znth0_cons.
  all: assert (Hnonnegative : Forall (fun a : Z => 0 <= a) ordered) by
    (eapply (nonnegative_from_indices__departure_update_a ordered n);
      [eassumption | intros k Hk;
        match goal with
        | Hb : forall j : Z, 0 <= j < ?nn -> 0 <= Znth j ?xs 0 <= 4000000,
          Hr : 0 <= ?kk < ?nn |- 0 <= Znth ?kk ?xs 0 =>
          pose proof (Hb kk Hr) as Hbound; lia end]).
  all: assert (Hfull : StudentsBy ordered time = ordered) by
    (unfold StudentsBy; apply full_filter__departure_update_a;
      change (Zlength (StudentsBy ordered time) = Zlength ordered); congruence).
  all: assert (Hnewminimum : DepartureMinimum ordered duration time
    (time*n-Znth n sums 0+retval)) by
    (eapply (fixed_departure_candidate_recurrence__departure_update_a ordered duration
      event_storage costs boarded sums n i i unique time retval);
      try eassumption; try lia; try congruence; try tauto;
      rewrite PreH3;
      eapply (hull_query_minimum__departure_update_a costs boarded sums slopes
        intercepts i head tail time); try eassumption; try lia;
      first [left; lia | right; congruence]).
  all: eapply (completed_departure_extension__departure_update_a ordered duration
    event_storage i time answer (time*n-Znth n sums 0+retval)).
  all: try eassumption.
  all: first
    [ solve [rewrite (sublist_split 0 (i+1) i event_storage) by lia;
        rewrite (sublist_single 0 i event_storage) by lia;
        f_equal; congruence]
    | solve [replace passengers with n in PreH1 by lia;
        rewrite app_Znth2 in PreH1 by lia;
        replace (i-Zlength costs) with 0 in PreH1 by lia;
        rewrite Znth0_cons in PreH1; exact PreH1] ].
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_2_split_goal_6 : minimum_waiting_with_workspace_entail_wit_19_2_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold DepartureEventsCover in *.
  all: try subst eligible.
  all: repeat rewrite Z.sub_0_r in *.

  all: assert (Hnonnegative : Forall (fun a : Z => 0 <= a) ordered) by
    (eapply (nonnegative_from_indices__departure_update_a ordered n);
      [eassumption | intros k Hk;
        match goal with
        | Hb : forall j : Z, 0 <= j < ?nn -> 0 <= Znth j ?xs 0 <= 4000000,
          Hr : 0 <= ?kk < ?nn |- 0 <= Znth ?kk ?xs 0 =>
          pose proof (Hb kk Hr) as Hbound; lia end]).
  all: assert (Hfull : StudentsBy ordered time = ordered) by
    (unfold StudentsBy; apply full_filter__departure_update_a;
      change (Zlength (StudentsBy ordered time) = Zlength ordered); congruence).
  all: assert (Hnewminimum : DepartureMinimum ordered duration time
    (time*n-Znth n sums 0+retval)) by
    (eapply (fixed_departure_candidate_recurrence__departure_update_a ordered duration
      event_storage costs boarded sums n i i unique time retval);
      try eassumption; try lia; try congruence; try tauto;
      rewrite PreH3;
      eapply (hull_query_minimum__departure_update_a costs boarded sums slopes
        intercepts i head tail time); try eassumption; try lia;
      first [left; lia | right; congruence]).
  all: eapply (departure_table_append__departure_update_a ordered duration event_storage
    costs boarded i time (time*n-Znth n sums 0+retval)).
  all: try eassumption; try congruence; try lia.
  all: first
    [ solve [rewrite Hfull; lia]
    | solve [eapply (departure_minimum_numeric__departure_update_a ordered duration time
        (time*n-Znth n sums 0+retval)); eauto; lia] ].
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_2_split_goal_7 : minimum_waiting_with_workspace_entail_wit_19_2_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_2_split_goal_spatial : minimum_waiting_with_workspace_entail_wit_19_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: replace count with (n * duration) by lia.
  all: rewrite IntArray.undef_seg_empty.
  all: cancel emp.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_2 : minimum_waiting_with_workspace_entail_wit_19_2.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_2_split_goal_spatial arrivals n duration times ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_2_split_goal_1 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_2_split_goal_2 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_2_split_goal_3 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_2_split_goal_4 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_2_split_goal_5 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_2_split_goal_6 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_2_split_goal_7 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_3_split_goal_1 : minimum_waiting_with_workspace_entail_wit_19_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold DepartureEventsCover in *.
  all: try subst eligible.
  all: rewrite last_prefix__departure_update_a by lia.
  all: eapply hull_cost_append__departure_update_a; eauto; lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_3_split_goal_2 : minimum_waiting_with_workspace_entail_wit_19_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold DepartureEventsCover in *.
  all: rewrite last_prefix__departure_update_a by lia.
  all: match goal with H : forall e : Z, 0 <= e /\ e < ?el -> Znth e ?evs 0 <= ?t - ?d |- Znth ?j ?evs 0 <= ?u - ?d => specialize (H j ltac:(lia)); lia end.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_3_split_goal_3 : minimum_waiting_with_workspace_entail_wit_19_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold DepartureEventsCover in *.
  all: try subst eligible.
  all: rewrite last_prefix__departure_update_a by lia.
  all: congruence.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_3_split_goal_4 : minimum_waiting_with_workspace_entail_wit_19_3_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold DepartureEventsCover in *.
  all: try subst eligible.
  all: repeat rewrite Z.sub_0_r in *.
  all: rewrite app_Znth2 by lia.
  all: replace (i-Zlength costs) with 0 by lia.
  all: rewrite Znth0_cons.
  all: eapply (complete_computed_nonnegative__departure_update_a ordered
    duration event_storage costs boarded sums n i i time retval_3).
  all: try eassumption; try congruence.
  all: rewrite PreH3.
  all: eapply (hull_query_minimum__departure_update_a costs boarded sums
    slopes intercepts i head tail time);
    try eassumption; try lia.
  all: first [left; lia | right; congruence].
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_3_split_goal_5 : minimum_waiting_with_workspace_entail_wit_19_3_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold DepartureEventsCover in *.
  all: try subst eligible.
  all: repeat rewrite Z.sub_0_r in *.
  all: rewrite app_Znth2 by lia.
  all: replace (i-Zlength costs) with 0 by lia.
  all: rewrite Znth0_cons.
  all: assert (Hnonnegative : Forall (fun a : Z => 0 <= a) ordered) by
    (eapply (nonnegative_from_indices__departure_update_a ordered n);
      [eassumption | intros k Hk;
        match goal with
        | Hb : forall j : Z, 0 <= j < ?nn -> 0 <= Znth j ?xs 0 <= 4000000,
          Hr : 0 <= ?kk < ?nn |- 0 <= Znth ?kk ?xs 0 =>
          pose proof (Hb kk Hr) as Hbound; lia end]).
  all: assert (Hfull : StudentsBy ordered time = ordered) by
    (unfold StudentsBy; apply full_filter__departure_update_a;
      change (Zlength (StudentsBy ordered time) = Zlength ordered); congruence).
  all: assert (Hnewminimum : DepartureMinimum ordered duration time
    (time*n-Znth n sums 0+retval_3)) by
    (eapply (fixed_departure_candidate_recurrence__departure_update_a ordered duration
      event_storage costs boarded sums n i i unique time retval_3);
      try eassumption; try lia; try congruence; try tauto;
      rewrite PreH3;
      eapply (hull_query_minimum__departure_update_a costs boarded sums slopes
        intercepts i head tail time); try eassumption; try lia;
      first [left; lia | right; congruence]).
  all: eapply (completed_departure_extension__departure_update_a ordered duration
    event_storage i time answer (time*n-Znth n sums 0+retval_3)).
  all: try eassumption.
  all: first
    [ solve [rewrite (sublist_split 0 (i+1) i event_storage) by lia;
        rewrite (sublist_single 0 i event_storage) by lia;
        f_equal; congruence]
    | solve [replace passengers with n in PreH1 by lia;
        rewrite app_Znth2 in PreH1 by lia;
        replace (i-Zlength costs) with 0 in PreH1 by lia;
        rewrite Znth0_cons in PreH1; exact PreH1] ].
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_3_split_goal_6 : minimum_waiting_with_workspace_entail_wit_19_3_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold DepartureEventsCover in *.
  all: try subst eligible.
  all: repeat rewrite Z.sub_0_r in *.

  all: assert (Hnonnegative : Forall (fun a : Z => 0 <= a) ordered) by
    (eapply (nonnegative_from_indices__departure_update_a ordered n);
      [eassumption | intros k Hk;
        match goal with
        | Hb : forall j : Z, 0 <= j < ?nn -> 0 <= Znth j ?xs 0 <= 4000000,
          Hr : 0 <= ?kk < ?nn |- 0 <= Znth ?kk ?xs 0 =>
          pose proof (Hb kk Hr) as Hbound; lia end]).
  all: assert (Hfull : StudentsBy ordered time = ordered) by
    (unfold StudentsBy; apply full_filter__departure_update_a;
      change (Zlength (StudentsBy ordered time) = Zlength ordered); congruence).
  all: assert (Hnewminimum : DepartureMinimum ordered duration time
    (time*n-Znth n sums 0+retval_3)) by
    (eapply (fixed_departure_candidate_recurrence__departure_update_a ordered duration
      event_storage costs boarded sums n i i unique time retval_3);
      try eassumption; try lia; try congruence; try tauto;
      rewrite PreH3;
      eapply (hull_query_minimum__departure_update_a costs boarded sums slopes
        intercepts i head tail time); try eassumption; try lia;
      first [left; lia | right; congruence]).
  all: eapply (departure_table_append__departure_update_a ordered duration event_storage
    costs boarded i time (time*n-Znth n sums 0+retval_3)).
  all: try eassumption; try congruence; try lia.
  all: first
    [ solve [rewrite Hfull; lia]
    | solve [eapply (departure_minimum_numeric__departure_update_a ordered duration time
        (time*n-Znth n sums 0+retval_3)); eauto; lia] ].
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_3_split_goal_7 : minimum_waiting_with_workspace_entail_wit_19_3_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_3_split_goal_spatial : minimum_waiting_with_workspace_entail_wit_19_3_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: replace count with (n * duration) by lia.
  all: rewrite IntArray.undef_seg_empty.
  all: cancel emp.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_3 : minimum_waiting_with_workspace_entail_wit_19_3.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_3_split_goal_spatial arrivals n duration times ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2 retval_3).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_3_split_goal_1 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2 retval_3).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_3_split_goal_2 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2 retval_3).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_3_split_goal_3 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2 retval_3).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_3_split_goal_4 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2 retval_3).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_3_split_goal_5 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2 retval_3).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_3_split_goal_6 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2 retval_3).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_3_split_goal_7 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2 retval_3).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_4_split_goal_1 : minimum_waiting_with_workspace_entail_wit_19_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold DepartureEventsCover in *.
  all: try replace eligible with i in * by lia.
  all: rewrite last_prefix__departure_update_a by lia.
  all: eapply hull_cost_append__departure_update_a; eauto; lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_4_split_goal_2 : minimum_waiting_with_workspace_entail_wit_19_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold DepartureEventsCover in *.
  all: rewrite last_prefix__departure_update_a by lia.
  all: match goal with H : forall e : Z, 0 <= e /\ e < ?el -> Znth e ?evs 0 <= ?t - ?d |- Znth ?j ?evs 0 <= ?u - ?d => specialize (H j ltac:(lia)); lia end.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_4_split_goal_3 : minimum_waiting_with_workspace_entail_wit_19_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold DepartureEventsCover in *.
  all: try replace eligible with i in * by lia.
  all: rewrite last_prefix__departure_update_a by lia.
  all: congruence.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_4_split_goal_4 : minimum_waiting_with_workspace_entail_wit_19_4_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold DepartureEventsCover in *.
  all: try replace eligible with i by lia.
  all: repeat rewrite Z.sub_0_r in *.
  all: rewrite app_Znth2 by lia.
  all: replace (i-Zlength costs) with 0 by lia.
  all: rewrite Znth0_cons.
  all: eapply (complete_computed_nonnegative__departure_update_a ordered
    duration event_storage costs boarded sums n i eligible time retval_3).
  all: try eassumption; try congruence.
  all: rewrite PreH3.
  all: eapply (hull_query_minimum__departure_update_a costs boarded sums
    slopes intercepts eligible head tail time);
    try eassumption; try lia.
  all: first [left; lia | right; congruence].
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_4_split_goal_5 : minimum_waiting_with_workspace_entail_wit_19_4_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold DepartureEventsCover in *.
  all: try replace eligible with i by lia.
  all: repeat rewrite Z.sub_0_r in *.
  all: rewrite app_Znth2 by lia.
  all: replace (i-Zlength costs) with 0 by lia.
  all: rewrite Znth0_cons.
  all: assert (Hnonnegative : Forall (fun a : Z => 0 <= a) ordered) by
    (eapply (nonnegative_from_indices__departure_update_a ordered n);
      [eassumption | intros k Hk;
        match goal with
        | Hb : forall j : Z, 0 <= j < ?nn -> 0 <= Znth j ?xs 0 <= 4000000,
          Hr : 0 <= ?kk < ?nn |- 0 <= Znth ?kk ?xs 0 =>
          pose proof (Hb kk Hr) as Hbound; lia end]).
  all: assert (Hfull : StudentsBy ordered time = ordered) by
    (unfold StudentsBy; apply full_filter__departure_update_a;
      change (Zlength (StudentsBy ordered time) = Zlength ordered); congruence).
  all: assert (Hnewminimum : DepartureMinimum ordered duration time
    (time*n-Znth n sums 0+retval_3)) by
    (eapply (fixed_departure_candidate_recurrence__departure_update_a ordered duration
      event_storage costs boarded sums n i eligible unique time retval_3);
      try eassumption; try lia; try congruence; try tauto;
      rewrite PreH3;
      eapply (hull_query_minimum__departure_update_a costs boarded sums slopes
        intercepts eligible head tail time); try eassumption; try lia;
      first [left; lia | right; congruence]).
  all: eapply (completed_departure_extension__departure_update_a ordered duration
    event_storage i time answer (time*n-Znth n sums 0+retval_3)).
  all: try eassumption.
  all: first
    [ solve [rewrite (sublist_split 0 (i+1) i event_storage) by lia;
        rewrite (sublist_single 0 i event_storage) by lia;
        f_equal; congruence]
    | solve [replace passengers with n in PreH1 by lia;
        rewrite app_Znth2 in PreH1 by lia;
        replace (i-Zlength costs) with 0 in PreH1 by lia;
        rewrite Znth0_cons in PreH1; exact PreH1] ].
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_4_split_goal_6 : minimum_waiting_with_workspace_entail_wit_19_4_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold DepartureEventsCover in *.
  all: try replace eligible with i by lia.
  all: repeat rewrite Z.sub_0_r in *.

  all: assert (Hnonnegative : Forall (fun a : Z => 0 <= a) ordered) by
    (eapply (nonnegative_from_indices__departure_update_a ordered n);
      [eassumption | intros k Hk;
        match goal with
        | Hb : forall j : Z, 0 <= j < ?nn -> 0 <= Znth j ?xs 0 <= 4000000,
          Hr : 0 <= ?kk < ?nn |- 0 <= Znth ?kk ?xs 0 =>
          pose proof (Hb kk Hr) as Hbound; lia end]).
  all: assert (Hfull : StudentsBy ordered time = ordered) by
    (unfold StudentsBy; apply full_filter__departure_update_a;
      change (Zlength (StudentsBy ordered time) = Zlength ordered); congruence).
  all: assert (Hnewminimum : DepartureMinimum ordered duration time
    (time*n-Znth n sums 0+retval_3)) by
    (eapply (fixed_departure_candidate_recurrence__departure_update_a ordered duration
      event_storage costs boarded sums n i eligible unique time retval_3);
      try eassumption; try lia; try congruence; try tauto;
      rewrite PreH3;
      eapply (hull_query_minimum__departure_update_a costs boarded sums slopes
        intercepts eligible head tail time); try eassumption; try lia;
      first [left; lia | right; congruence]).
  all: eapply (departure_table_append__departure_update_a ordered duration event_storage
    costs boarded i time (time*n-Znth n sums 0+retval_3)).
  all: try eassumption; try congruence; try lia.
  all: first
    [ solve [rewrite Hfull; lia]
    | solve [eapply (departure_minimum_numeric__departure_update_a ordered duration time
        (time*n-Znth n sums 0+retval_3)); eauto; lia] ].
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_4_split_goal_7 : minimum_waiting_with_workspace_entail_wit_19_4_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold DepartureEventsCover in *.
  all: rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_4_split_goal_spatial : minimum_waiting_with_workspace_entail_wit_19_4_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: replace count with (n * duration) by lia.
  all: rewrite IntArray.undef_seg_empty.
  all: cancel emp.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_4 : minimum_waiting_with_workspace_entail_wit_19_4.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_4_split_goal_spatial arrivals n duration times ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2 retval_3).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_4_split_goal_1 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2 retval_3).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_4_split_goal_2 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2 retval_3).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_4_split_goal_3 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2 retval_3).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_4_split_goal_4 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2 retval_3).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_4_split_goal_5 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2 retval_3).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_4_split_goal_6 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2 retval_3).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_4_split_goal_7 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2 retval_3).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_5_split_goal_1 : minimum_waiting_with_workspace_entail_wit_19_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: subst.
  all: rewrite prefix_endpoint__departure_update_b by lia.
  all: apply envelope_append__departure_update_b; [lia|assumption].
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_5_split_goal_2 : minimum_waiting_with_workspace_entail_wit_19_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: subst.
  all: rewrite prefix_endpoint__departure_update_b by lia.
  all: auto.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_5_split_goal_3 : minimum_waiting_with_workspace_entail_wit_19_5_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: subst.
  all: rewrite prefix_endpoint__departure_update_b by lia.
  all: reflexivity.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_5_split_goal_4 : minimum_waiting_with_workspace_entail_wit_19_5_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: subst.
  all: match goal with
  | |- BestCompletedDeparture ?arr ?duration ?events (?index+1) ?answer =>
      eapply (completed_departure_extension__departure_update_b arr duration events index answer (Znth index events 0)); eauto; lia
  end.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_5_split_goal_5 : minimum_waiting_with_workspace_entail_wit_19_5_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: subst.
  all: unfold DepartureEventsCover in *.
  all: repeat rewrite Z.sub_0_r in *.
  all: lazymatch goal with
  | |- DepartureTable ?arr ?duration ?events ?costs ?boarded (?index+1) =>
      lazymatch goal with
      | Henv : HullEnvelope ?basecosts boarded ?sums ?slopes ?intercepts _ _ ?qEligible ?qHead ?qTail ?qTime |- _ =>
          lazymatch goal with
          | Horder : increasing (sublist 0 ?qUnique events) |- _ =>
              eapply hull_departure_table_step__departure_update_b with
                (n:=Zlength arr) (eligible:=qEligible) (head:=qHead) (tail:=qTail) (time:=qTime) (unique:=qUnique); eauto; try lia
          end
      end
  end.
  all: first [left; lia | right; lia].
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_5_split_goal_6 : minimum_waiting_with_workspace_entail_wit_19_5_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: subst.
  all: rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_5_split_goal_spatial : minimum_waiting_with_workspace_entail_wit_19_5_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: subst.
  all: match goal with
  | |- context [IntArray.undef_seg ?base ?lo ?hi] => replace hi with lo by lia
  end.
  all: rewrite IntArray.undef_seg_empty.
  all: cancel emp.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_5 : minimum_waiting_with_workspace_entail_wit_19_5.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_5_split_goal_spatial arrivals n duration times ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2 retval_3).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_5_split_goal_1 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2 retval_3).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_5_split_goal_2 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2 retval_3).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_5_split_goal_3 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2 retval_3).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_5_split_goal_4 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2 retval_3).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_5_split_goal_5 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2 retval_3).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_5_split_goal_6 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2 retval_3).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_6_split_goal_1 : minimum_waiting_with_workspace_entail_wit_19_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: subst.
  all: rewrite prefix_endpoint__departure_update_b by lia.
  all: apply envelope_append__departure_update_b; [lia|assumption].
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_6_split_goal_2 : minimum_waiting_with_workspace_entail_wit_19_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: subst.
  all: rewrite prefix_endpoint__departure_update_b by lia.
  all: auto.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_6_split_goal_3 : minimum_waiting_with_workspace_entail_wit_19_6_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: subst.
  all: rewrite prefix_endpoint__departure_update_b by lia.
  all: reflexivity.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_6_split_goal_4 : minimum_waiting_with_workspace_entail_wit_19_6_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: subst.
  all: match goal with
  | |- BestCompletedDeparture ?arr ?duration ?events (?index+1) ?answer =>
      eapply (completed_departure_extension__departure_update_b arr duration events index answer (Znth index events 0)); eauto; lia
  end.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_6_split_goal_5 : minimum_waiting_with_workspace_entail_wit_19_6_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: subst.
  all: unfold DepartureEventsCover in *.
  all: repeat rewrite Z.sub_0_r in *.
  all: lazymatch goal with
  | |- DepartureTable ?arr ?duration ?events ?costs ?boarded (?index+1) =>
      lazymatch goal with
      | Henv : HullEnvelope ?basecosts boarded ?sums ?slopes ?intercepts _ _ ?qEligible ?qHead ?qTail ?qTime |- _ =>
          lazymatch goal with
          | Horder : increasing (sublist 0 ?qUnique events) |- _ =>
              eapply hull_departure_table_step__departure_update_b with
                (n:=Zlength arr) (eligible:=qEligible) (head:=qHead) (tail:=qTail) (time:=qTime) (unique:=qUnique); eauto; try lia
          end
      end
  end.
  all: first [left; lia | right; lia].
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_6_split_goal_6 : minimum_waiting_with_workspace_entail_wit_19_6_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_6_split_goal_spatial : minimum_waiting_with_workspace_entail_wit_19_6_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: subst.
  all: match goal with
  | |- context [IntArray.undef_seg ?base ?lo ?hi] => replace hi with lo by lia
  end.
  all: rewrite IntArray.undef_seg_empty.
  all: cancel emp.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_6 : minimum_waiting_with_workspace_entail_wit_19_6.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_6_split_goal_spatial arrivals n duration times ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2 retval_3).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_6_split_goal_1 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2 retval_3).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_6_split_goal_2 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2 retval_3).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_6_split_goal_3 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2 retval_3).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_6_split_goal_4 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2 retval_3).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_6_split_goal_5 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2 retval_3).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_6_split_goal_6 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2 retval_3).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_7_split_goal_1 : minimum_waiting_with_workspace_entail_wit_19_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: subst.
  all: rewrite prefix_endpoint__departure_update_b by lia.
  all: apply envelope_append__departure_update_b; [lia|assumption].
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_7_split_goal_2 : minimum_waiting_with_workspace_entail_wit_19_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: subst.
  all: rewrite prefix_endpoint__departure_update_b by lia.
  all: auto.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_7_split_goal_3 : minimum_waiting_with_workspace_entail_wit_19_7_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: subst.
  all: rewrite prefix_endpoint__departure_update_b by lia.
  all: reflexivity.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_7_split_goal_4 : minimum_waiting_with_workspace_entail_wit_19_7_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: subst.
  all: match goal with
  | |- BestCompletedDeparture ?arr ?duration ?events (?index+1) ?answer =>
      eapply (completed_departure_extension__departure_update_b arr duration events index answer (Znth index events 0)); eauto; lia
  end.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_7_split_goal_5 : minimum_waiting_with_workspace_entail_wit_19_7_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: subst.
  all: unfold DepartureEventsCover in *.
  all: repeat rewrite Z.sub_0_r in *.
  all: lazymatch goal with
  | |- DepartureTable ?arr ?duration ?events ?costs ?boarded (?index+1) =>
      lazymatch goal with
      | Henv : HullEnvelope ?basecosts boarded ?sums ?slopes ?intercepts _ _ ?qEligible ?qHead ?qTail ?qTime |- _ =>
          lazymatch goal with
          | Horder : increasing (sublist 0 ?qUnique events) |- _ =>
              eapply hull_departure_table_step__departure_update_b with
                (n:=Zlength arr) (eligible:=qEligible) (head:=qHead) (tail:=qTail) (time:=qTime) (unique:=qUnique); eauto; try lia
          end
      end
  end.
  all: first [left; lia | right; lia].
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_7_split_goal_6 : minimum_waiting_with_workspace_entail_wit_19_7_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_7_split_goal_spatial : minimum_waiting_with_workspace_entail_wit_19_7_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: subst.
  all: match goal with
  | |- context [IntArray.undef_seg ?base ?lo ?hi] => replace hi with lo by lia
  end.
  all: rewrite IntArray.undef_seg_empty.
  all: cancel emp.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_7 : minimum_waiting_with_workspace_entail_wit_19_7.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_7_split_goal_spatial arrivals n duration times ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_7_split_goal_1 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_7_split_goal_2 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_7_split_goal_3 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_7_split_goal_4 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_7_split_goal_5 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_7_split_goal_6 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_8_split_goal_1 : minimum_waiting_with_workspace_entail_wit_19_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: subst.
  all: rewrite prefix_endpoint__departure_update_b by lia.
  all: apply envelope_append__departure_update_b; [lia|assumption].
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_8_split_goal_2 : minimum_waiting_with_workspace_entail_wit_19_8_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: subst.
  all: rewrite prefix_endpoint__departure_update_b by lia.
  all: auto.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_8_split_goal_3 : minimum_waiting_with_workspace_entail_wit_19_8_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: subst.
  all: rewrite prefix_endpoint__departure_update_b by lia.
  all: reflexivity.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_8_split_goal_4 : minimum_waiting_with_workspace_entail_wit_19_8_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: subst.
  all: match goal with
  | |- BestCompletedDeparture ?arr ?duration ?events (?index+1) ?answer =>
      eapply (completed_departure_extension__departure_update_b arr duration events index answer (Znth index events 0)); eauto; lia
  end.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_8_split_goal_5 : minimum_waiting_with_workspace_entail_wit_19_8_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: subst.
  all: unfold DepartureEventsCover in *.
  all: repeat rewrite Z.sub_0_r in *.
  all: lazymatch goal with
  | |- DepartureTable ?arr ?duration ?events ?costs ?boarded (?index+1) =>
      lazymatch goal with
      | Henv : HullEnvelope ?basecosts boarded ?sums ?slopes ?intercepts _ _ ?qEligible ?qHead ?qTail ?qTime |- _ =>
          lazymatch goal with
          | Horder : increasing (sublist 0 ?qUnique events) |- _ =>
              eapply hull_departure_table_step__departure_update_b with
                (n:=Zlength arr) (eligible:=qEligible) (head:=qHead) (tail:=qTail) (time:=qTime) (unique:=qUnique); eauto; try lia
          end
      end
  end.
  all: first [left; lia | right; lia].
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_8_split_goal_6 : minimum_waiting_with_workspace_entail_wit_19_8_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: subst.
  all: rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_8_split_goal_spatial : minimum_waiting_with_workspace_entail_wit_19_8_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: subst.
  all: match goal with
  | |- context [IntArray.undef_seg ?base ?lo ?hi] => replace hi with lo by lia
  end.
  all: rewrite IntArray.undef_seg_empty.
  all: cancel emp.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_8 : minimum_waiting_with_workspace_entail_wit_19_8.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_8_split_goal_spatial arrivals n duration times ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_8_split_goal_1 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_8_split_goal_2 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_8_split_goal_3 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_8_split_goal_4 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_8_split_goal_5 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_8_split_goal_6 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_9_split_goal_1 : minimum_waiting_with_workspace_entail_wit_19_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try subst time; try subst eligible.
  all: rewrite prefix_last__departure_update_c by lia.
  all: eapply envelope_append__departure_update_c; [lia|eassumption].
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_9_split_goal_2 : minimum_waiting_with_workspace_entail_wit_19_9_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try subst time; try subst eligible.
  all: rewrite prefix_last__departure_update_c by lia.
  all: intros; eauto.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_9_split_goal_3 : minimum_waiting_with_workspace_entail_wit_19_9_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try subst time; try subst eligible.
  all: rewrite prefix_last__departure_update_c by lia.
  all: congruence.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_9_split_goal_4 : minimum_waiting_with_workspace_entail_wit_19_9_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try subst passengers.
  all: rewrite !Z.sub_0_r in *.
  all: assert (Hnonnegative : Forall (fun arrival => 0 <= arrival) ordered) by
    (eapply indexed_nonnegative__departure_update_c with (n := n); eassumption).
  all: assert (Hminimum : DepartureMinimum ordered duration time
    (time * n - Znth n sums 0 + retval)) by
    (eapply new_departure_from_hull__departure_update_c with
      (events := event_storage) (costs := costs) (boarded := boarded) (sums := sums)
      (slopes := slopes) (intercepts := intercepts) (i := i) (unique := unique)
      (eligible := eligible) (head := head) (tail := tail); eauto; try lia;
      try (left; lia); try (right; lia)).
  all: assert (Hlookup : Znth i (app costs (cons (time * n - Znth n sums 0 + retval) (@nil Z))) 0 =
    time * n - Znth n sums 0 + retval) by
    (rewrite app_Znth2 by lia; replace (i - Zlength costs) with 0 by lia; reflexivity).
  all: rewrite Hlookup in *.
  all: eapply completed_departure_extension__departure_update_c with
    (cost := time * n - Znth n sums 0 + retval); eauto; try lia.
  all: congruence.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_9_split_goal_5 : minimum_waiting_with_workspace_entail_wit_19_9_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try subst passengers.
  all: rewrite !Z.sub_0_r in *.
  all: assert (Hnonnegative : Forall (fun arrival => 0 <= arrival) ordered) by
    (eapply indexed_nonnegative__departure_update_c with (n := n); eassumption).
  all: assert (Hminimum : DepartureMinimum ordered duration time
    (time * n - Znth n sums 0 + retval)) by
    (eapply new_departure_from_hull__departure_update_c with
      (events := event_storage) (costs := costs) (boarded := boarded) (sums := sums)
      (slopes := slopes) (intercepts := intercepts) (i := i) (unique := unique)
      (eligible := eligible) (head := head) (tail := tail); eauto; try lia;
      try (left; lia); try (right; lia)).
  all: assert (Hlookup : Znth i (app costs (cons (time * n - Znth n sums 0 + retval) (@nil Z))) 0 =
    time * n - Znth n sums 0 + retval) by
    (rewrite app_Znth2 by lia; replace (i - Zlength costs) with 0 by lia; reflexivity).
  all: rewrite Hlookup in *.
  all: eapply departure_table_extend__departure_update_c; eauto; try lia.
  all: try congruence.
  all: eapply departure_numeric_bounds__departure_update_c with
    (arrivals := ordered) (duration := duration) (final := time)
    (cost := time * n - Znth n sums 0 + retval) (n := n); eauto; try lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_9_split_goal_6 : minimum_waiting_with_workspace_entail_wit_19_9_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_9_split_goal_spatial : minimum_waiting_with_workspace_entail_wit_19_9_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try subst count.
  all: replace (n * duration) with (Zlength event_storage) by lia.
  all: rewrite IntArray.undef_seg_empty.
  all: cancel emp.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_9 : minimum_waiting_with_workspace_entail_wit_19_9.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_9_split_goal_spatial arrivals n duration times ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_9_split_goal_1 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_9_split_goal_2 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_9_split_goal_3 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_9_split_goal_4 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_9_split_goal_5 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_9_split_goal_6 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_10_split_goal_1 : minimum_waiting_with_workspace_entail_wit_19_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try subst time; try subst eligible.
  all: rewrite prefix_last__departure_update_c by lia.
  all: eapply envelope_append__departure_update_c; [lia|eassumption].
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_10_split_goal_2 : minimum_waiting_with_workspace_entail_wit_19_10_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try subst time; try subst eligible.
  all: rewrite prefix_last__departure_update_c by lia.
  all: intros; eauto.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_10_split_goal_3 : minimum_waiting_with_workspace_entail_wit_19_10_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try subst time; try subst eligible.
  all: rewrite prefix_last__departure_update_c by lia.
  all: congruence.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_10_split_goal_4 : minimum_waiting_with_workspace_entail_wit_19_10_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try subst passengers; try subst eligible.
  all: rewrite !Z.sub_0_r in *.
  all: exfalso; eapply equal_eligible_impossible__departure_update_c with
    (arrivals := ordered) (duration := duration) (events := event_storage)
    (sums := sums) (costs := costs) (slopes := slopes) (intercepts := intercepts)
    (n := n) (i := i) (unique := unique) (head := head) (tail := tail)
    (time := time) (retval := retval) (answer := answer); eauto; try lia.
  all: match goal with
  | Hbounds : HullCoefficientsBounded _ _ _ |- _ =>
      intros index Hindex; pose proof (Hbounds index Hindex); tauto
  end.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_10_split_goal_5 : minimum_waiting_with_workspace_entail_wit_19_10_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try subst passengers; try subst eligible.
  all: rewrite !Z.sub_0_r in *.
  all: exfalso; eapply equal_eligible_impossible__departure_update_c with
    (arrivals := ordered) (duration := duration) (events := event_storage)
    (sums := sums) (costs := costs) (slopes := slopes) (intercepts := intercepts)
    (n := n) (i := i) (unique := unique) (head := head) (tail := tail)
    (time := time) (retval := retval) (answer := answer); eauto; try lia.
  all: match goal with
  | Hbounds : HullCoefficientsBounded _ _ _ |- _ =>
      intros index Hindex; pose proof (Hbounds index Hindex); tauto
  end.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_10_split_goal_6 : minimum_waiting_with_workspace_entail_wit_19_10_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_10_split_goal_spatial : minimum_waiting_with_workspace_entail_wit_19_10_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try subst count.
  all: replace (n * duration) with (Zlength event_storage) by lia.
  all: rewrite IntArray.undef_seg_empty.
  all: cancel emp.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_10 : minimum_waiting_with_workspace_entail_wit_19_10.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_10_split_goal_spatial arrivals n duration times ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_10_split_goal_1 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_10_split_goal_2 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_10_split_goal_3 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_10_split_goal_4 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_10_split_goal_5 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_10_split_goal_6 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_11_split_goal_1 : minimum_waiting_with_workspace_entail_wit_19_11_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try subst time; try subst eligible.
  all: rewrite prefix_last__departure_update_c by lia.
  all: eapply envelope_append__departure_update_c; [lia|eassumption].
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_11_split_goal_2 : minimum_waiting_with_workspace_entail_wit_19_11_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try subst time; try subst eligible.
  all: rewrite prefix_last__departure_update_c by lia.
  all: intros; eauto.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_11_split_goal_3 : minimum_waiting_with_workspace_entail_wit_19_11_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try subst time; try subst eligible.
  all: rewrite prefix_last__departure_update_c by lia.
  all: congruence.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_11_split_goal_4 : minimum_waiting_with_workspace_entail_wit_19_11_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try subst passengers; try subst eligible.
  all: rewrite !Z.sub_0_r in *.
  all: exfalso; eapply equal_eligible_impossible__departure_update_c with
    (arrivals := ordered) (duration := duration) (events := event_storage)
    (sums := sums) (costs := costs) (slopes := slopes) (intercepts := intercepts)
    (n := n) (i := i) (unique := unique) (head := head) (tail := tail)
    (time := time) (retval := retval_3) (answer := answer); eauto; try lia.
  all: match goal with
  | Hbounds : HullCoefficientsBounded _ _ _ |- _ =>
      intros index Hindex; pose proof (Hbounds index Hindex); tauto
  end.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_11_split_goal_5 : minimum_waiting_with_workspace_entail_wit_19_11_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try subst passengers; try subst eligible.
  all: rewrite !Z.sub_0_r in *.
  all: exfalso; eapply equal_eligible_impossible__departure_update_c with
    (arrivals := ordered) (duration := duration) (events := event_storage)
    (sums := sums) (costs := costs) (slopes := slopes) (intercepts := intercepts)
    (n := n) (i := i) (unique := unique) (head := head) (tail := tail)
    (time := time) (retval := retval_3) (answer := answer); eauto; try lia.
  all: match goal with
  | Hbounds : HullCoefficientsBounded _ _ _ |- _ =>
      intros index Hindex; pose proof (Hbounds index Hindex); tauto
  end.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_11_split_goal_6 : minimum_waiting_with_workspace_entail_wit_19_11_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_11_split_goal_spatial : minimum_waiting_with_workspace_entail_wit_19_11_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try subst count.
  all: replace (n * duration) with (Zlength event_storage) by lia.
  all: rewrite IntArray.undef_seg_empty.
  all: cancel emp.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_11 : minimum_waiting_with_workspace_entail_wit_19_11.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_11_split_goal_spatial arrivals n duration times ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2 retval_3).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_11_split_goal_1 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2 retval_3).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_11_split_goal_2 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2 retval_3).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_11_split_goal_3 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2 retval_3).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_11_split_goal_4 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2 retval_3).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_11_split_goal_5 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2 retval_3).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_11_split_goal_6 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2 retval_3).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_12_split_goal_1 : minimum_waiting_with_workspace_entail_wit_19_12_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try subst time; try subst eligible.
  all: rewrite prefix_last__departure_update_c by lia.
  all: eapply envelope_append__departure_update_c; [lia|eassumption].
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_12_split_goal_2 : minimum_waiting_with_workspace_entail_wit_19_12_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try subst time; try subst eligible.
  all: rewrite prefix_last__departure_update_c by lia.
  all: intros; eauto.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_12_split_goal_3 : minimum_waiting_with_workspace_entail_wit_19_12_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try subst time; try subst eligible.
  all: rewrite prefix_last__departure_update_c by lia.
  all: congruence.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_12_split_goal_4 : minimum_waiting_with_workspace_entail_wit_19_12_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try subst passengers.
  all: rewrite !Z.sub_0_r in *.
  all: assert (Hnonnegative : Forall (fun arrival => 0 <= arrival) ordered) by
    (eapply indexed_nonnegative__departure_update_c with (n := n); eassumption).
  all: assert (Hminimum : DepartureMinimum ordered duration time
    (time * n - Znth n sums 0 + retval_3)) by
    (eapply new_departure_from_hull__departure_update_c with
      (events := event_storage) (costs := costs) (boarded := boarded) (sums := sums)
      (slopes := slopes) (intercepts := intercepts) (i := i) (unique := unique)
      (eligible := eligible) (head := head) (tail := tail); eauto; try lia;
      try (left; lia); try (right; lia)).
  all: assert (Hlookup : Znth i (app costs (cons (time * n - Znth n sums 0 + retval_3) (@nil Z))) 0 =
    time * n - Znth n sums 0 + retval_3) by
    (rewrite app_Znth2 by lia; replace (i - Zlength costs) with 0 by lia; reflexivity).
  all: rewrite Hlookup in *.
  all: eapply completed_departure_extension__departure_update_c with
    (cost := time * n - Znth n sums 0 + retval_3); eauto; try lia.
  all: congruence.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_12_split_goal_5 : minimum_waiting_with_workspace_entail_wit_19_12_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try subst passengers.
  all: rewrite !Z.sub_0_r in *.
  all: assert (Hnonnegative : Forall (fun arrival => 0 <= arrival) ordered) by
    (eapply indexed_nonnegative__departure_update_c with (n := n); eassumption).
  all: assert (Hminimum : DepartureMinimum ordered duration time
    (time * n - Znth n sums 0 + retval_3)) by
    (eapply new_departure_from_hull__departure_update_c with
      (events := event_storage) (costs := costs) (boarded := boarded) (sums := sums)
      (slopes := slopes) (intercepts := intercepts) (i := i) (unique := unique)
      (eligible := eligible) (head := head) (tail := tail); eauto; try lia;
      try (left; lia); try (right; lia)).
  all: assert (Hlookup : Znth i (app costs (cons (time * n - Znth n sums 0 + retval_3) (@nil Z))) 0 =
    time * n - Znth n sums 0 + retval_3) by
    (rewrite app_Znth2 by lia; replace (i - Zlength costs) with 0 by lia; reflexivity).
  all: rewrite Hlookup in *.
  all: eapply departure_table_extend__departure_update_c; eauto; try lia.
  all: try congruence.
  all: eapply departure_numeric_bounds__departure_update_c with
    (arrivals := ordered) (duration := duration) (final := time)
    (cost := time * n - Znth n sums 0 + retval_3) (n := n); eauto; try lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_12_split_goal_6 : minimum_waiting_with_workspace_entail_wit_19_12_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_12_split_goal_spatial : minimum_waiting_with_workspace_entail_wit_19_12_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try subst count.
  all: replace (n * duration) with (Zlength event_storage) by lia.
  all: rewrite IntArray.undef_seg_empty.
  all: cancel emp.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_entail_wit_19_12 : minimum_waiting_with_workspace_entail_wit_19_12.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_12_split_goal_spatial arrivals n duration times ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2 retval_3).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_12_split_goal_1 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2 retval_3).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_12_split_goal_2 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2 retval_3).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_12_split_goal_3 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2 retval_3).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_12_split_goal_4 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2 retval_3).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_12_split_goal_5 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2 retval_3).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_entail_wit_19_12_split_goal_6 arrivals n duration ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2 retval_3).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_return_wit_1_split_goal_1 : minimum_waiting_with_workspace_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: unfold DepartureEventsCover in PreH23.
  all: assert (HE : i = unique) by lia.
  all: subst i.
  all: replace (Zlength costs) with unique in PreH27 by lia.
  all: eapply (minimum_waiting_permutation__schedule_final arrivals ordered duration answer);
    [eassumption |].
  all: eapply (completed_minimum__schedule_final ordered duration event_storage unique answer).
  all: try lia.
  - eapply (arrival_bounds__schedule_final ordered n); eassumption.
  - intros candidate HC. apply PreH23. exact HC.
  - exact PreH27.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_return_wit_1_split_goal_spatial : minimum_waiting_with_workspace_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (n * duration) with count by lia.
  sep_apply_l_atomic (IntArray.full_to_seg times count event_storage).
  sep_apply_l_atomic (Int64Array.seg_to_undef_seg prefix_sum 0 (n + 1) sums).
  sep_apply_l_atomic (IntArray.seg_to_undef_seg times 0 count event_storage).
  sep_apply_l_atomic (Int64Array.seg_to_undef_seg dp 0 i costs).
  sep_apply_l_atomic (IntArray.seg_to_undef_seg served 0 i boarded).
  sep_apply_l_atomic (Int64Array.seg_to_undef_seg hull_slope 0 tail slopes).
  sep_apply_l_atomic (Int64Array.seg_to_undef_seg hull_intercept 0 tail intercepts).
  sep_apply_l_atomic (Int64Array.undef_seg_merge_to_undef_seg dp 0 i count ltac:(lia)).
  sep_apply_l_atomic (IntArray.undef_seg_merge_to_undef_seg served 0 i count ltac:(lia)).
  sep_apply_l_atomic (Int64Array.undef_seg_merge_to_undef_seg hull_slope 0 tail (count + 1) ltac:(lia)).
  sep_apply_l_atomic (Int64Array.undef_seg_merge_to_undef_seg hull_intercept 0 tail (count + 1) ltac:(lia)).
  unfold IntArray.undef_full, Int64Array.undef_full,
    IntArray.undef_seg, Int64Array.undef_seg, indexed_undef_full.
  rewrite ?Z.sub_0_r.
  cancel.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_return_wit_1 : minimum_waiting_with_workspace_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_minimum_waiting_with_workspace_return_wit_1_split_goal_spatial arrivals n duration times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_return_wit_1_split_goal_1 arrivals n duration times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible head passengers).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_29_pure_split_goal_1 : minimum_waiting_with_workspace_partial_solve_wit_29_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold HullCoefficientsBounded in *.
  dump_pre_spatial.
  rewrite Z.sub_0_r.
  pose proof (PreH78 (tail - 2) ltac:(lia)) as [[Hlo Hhi] [Hb0 Hbhi]].
  lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_29_pure_split_goal_2 : minimum_waiting_with_workspace_partial_solve_wit_29_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold HullCoefficientsBounded in *.
  dump_pre_spatial.
  rewrite Z.sub_0_r.
  pose proof (PreH78 (tail - 2) ltac:(lia)) as [[Hlo Hhi] [Hb0 Hbhi]].
  lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_29_pure_split_goal_3 : minimum_waiting_with_workspace_partial_solve_wit_29_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold HullCoefficientsBounded in *.
  dump_pre_spatial.
  rewrite Z.sub_0_r.
  pose proof (PreH78 (tail - 1) ltac:(lia)) as [[Hlo Hhi] [Hb0 Hbhi]].
  lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_29_pure_split_goal_4 : minimum_waiting_with_workspace_partial_solve_wit_29_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold HullCoefficientsBounded in *.
  dump_pre_spatial.
  rewrite Z.sub_0_r.
  pose proof (PreH78 (tail - 1) ltac:(lia)) as [[Hlo Hhi] [Hb0 Hbhi]].
  lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_29_pure_split_goal_5 : minimum_waiting_with_workspace_partial_solve_wit_29_pure_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold HullCoefficientsBounded in *.
  dump_pre_spatial.
  rewrite Z.sub_0_r.
  pose proof (PreH78 (tail - 2) ltac:(lia)) as [[Hlo Hhi] [Hb0 Hbhi]].
  lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_29_pure_split_goal_6 : minimum_waiting_with_workspace_partial_solve_wit_29_pure_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold HullCoefficientsBounded in *.
  dump_pre_spatial.
  rewrite Z.sub_0_r.
  pose proof (PreH78 (tail - 2) ltac:(lia)) as [[Hlo Hhi] [Hb0 Hbhi]].
  lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_29_pure_split_goal_7 : minimum_waiting_with_workspace_partial_solve_wit_29_pure_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold HullCoefficientsBounded in *.
  dump_pre_spatial.
  rewrite Z.sub_0_r.
  pose proof (PreH78 (tail - 1) ltac:(lia)) as [[Hlo Hhi] [Hb0 Hbhi]].
  lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_29_pure_split_goal_8 : minimum_waiting_with_workspace_partial_solve_wit_29_pure_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold HullCoefficientsBounded in *.
  dump_pre_spatial.
  rewrite Z.sub_0_r.
  pose proof (PreH78 (tail - 1) ltac:(lia)) as [[Hlo Hhi] [Hb0 Hbhi]].
  lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_29_pure : minimum_waiting_with_workspace_partial_solve_wit_29_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_minimum_waiting_with_workspace_partial_solve_wit_29_pure_split_goal_1 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers line_slope line_intercept).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_partial_solve_wit_29_pure_split_goal_2 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers line_slope line_intercept).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_partial_solve_wit_29_pure_split_goal_3 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers line_slope line_intercept).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_partial_solve_wit_29_pure_split_goal_4 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers line_slope line_intercept).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_partial_solve_wit_29_pure_split_goal_5 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers line_slope line_intercept).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_partial_solve_wit_29_pure_split_goal_6 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers line_slope line_intercept).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_partial_solve_wit_29_pure_split_goal_7 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers line_slope line_intercept).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_partial_solve_wit_29_pure_split_goal_8 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers line_slope line_intercept).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_44_pure_split_goal_1 : minimum_waiting_with_workspace_partial_solve_wit_44_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  repeat rewrite Z.sub_0_r.
  match goal with
  | H : HullCoefficientsBounded _ _ _ |- _ =>
      unfold HullCoefficientsBounded in H;
      pose proof (H head ltac:(lia)) as [[Hlo Hhi] [Hb0 Hbhi]]
  end.
  lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_44_pure_split_goal_2 : minimum_waiting_with_workspace_partial_solve_wit_44_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  repeat rewrite Z.sub_0_r.
  match goal with
  | H : HullCoefficientsBounded _ _ _ |- _ =>
      unfold HullCoefficientsBounded in H;
      pose proof (H head ltac:(lia)) as [[Hlo Hhi] [Hb0 Hbhi]]
  end.
  lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_44_pure_split_goal_3 : minimum_waiting_with_workspace_partial_solve_wit_44_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  repeat rewrite Z.sub_0_r.
  match goal with
  | H : HullCoefficientsBounded _ _ _ |- _ =>
      unfold HullCoefficientsBounded in H;
      pose proof (H head ltac:(lia)) as [[Hlo Hhi] [Hb0 Hbhi]]
  end.
  lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_44_pure_split_goal_4 : minimum_waiting_with_workspace_partial_solve_wit_44_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  repeat rewrite Z.sub_0_r.
  match goal with
  | H : HullCoefficientsBounded _ _ _ |- _ =>
      unfold HullCoefficientsBounded in H;
      pose proof (H head ltac:(lia)) as [[Hlo Hhi] [Hb0 Hbhi]]
  end.
  lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_44_pure : minimum_waiting_with_workspace_partial_solve_wit_44_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_minimum_waiting_with_workspace_partial_solve_wit_44_pure_split_goal_1 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_partial_solve_wit_44_pure_split_goal_2 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_partial_solve_wit_44_pure_split_goal_3 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_partial_solve_wit_44_pure_split_goal_4 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_45_pure_split_goal_1 : minimum_waiting_with_workspace_partial_solve_wit_45_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  repeat rewrite Z.sub_0_r.
  match goal with
  | H : HullCoefficientsBounded _ _ _ |- _ =>
      unfold HullCoefficientsBounded in H;
      pose proof (H head ltac:(lia)) as [[Hlo Hhi] [Hb0 Hbhi]]
  end.
  lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_45_pure_split_goal_2 : minimum_waiting_with_workspace_partial_solve_wit_45_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  repeat rewrite Z.sub_0_r.
  match goal with
  | H : HullCoefficientsBounded _ _ _ |- _ =>
      unfold HullCoefficientsBounded in H;
      pose proof (H head ltac:(lia)) as [[Hlo Hhi] [Hb0 Hbhi]]
  end.
  lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_45_pure_split_goal_3 : minimum_waiting_with_workspace_partial_solve_wit_45_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  repeat rewrite Z.sub_0_r.
  match goal with
  | H : HullCoefficientsBounded _ _ _ |- _ =>
      unfold HullCoefficientsBounded in H;
      pose proof (H head ltac:(lia)) as [[Hlo Hhi] [Hb0 Hbhi]]
  end.
  lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_45_pure_split_goal_4 : minimum_waiting_with_workspace_partial_solve_wit_45_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  repeat rewrite Z.sub_0_r.
  match goal with
  | H : HullCoefficientsBounded _ _ _ |- _ =>
      unfold HullCoefficientsBounded in H;
      pose proof (H head ltac:(lia)) as [[Hlo Hhi] [Hb0 Hbhi]]
  end.
  lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_45_pure : minimum_waiting_with_workspace_partial_solve_wit_45_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_minimum_waiting_with_workspace_partial_solve_wit_45_pure_split_goal_1 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_partial_solve_wit_45_pure_split_goal_2 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_partial_solve_wit_45_pure_split_goal_3 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_partial_solve_wit_45_pure_split_goal_4 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_50_pure_split_goal_1 : minimum_waiting_with_workspace_partial_solve_wit_50_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  repeat rewrite Z.sub_0_r.
  match goal with
  | H : HullCoefficientsBounded _ _ _ |- _ =>
      unfold HullCoefficientsBounded in H;
      pose proof (H (head + 1) ltac:(lia)) as [[Hlo Hhi] [Hb0 Hbhi]]
  end.
  lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_50_pure_split_goal_2 : minimum_waiting_with_workspace_partial_solve_wit_50_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  repeat rewrite Z.sub_0_r.
  match goal with
  | H : HullCoefficientsBounded _ _ _ |- _ =>
      unfold HullCoefficientsBounded in H;
      pose proof (H (head + 1) ltac:(lia)) as [[Hlo Hhi] [Hb0 Hbhi]]
  end.
  lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_50_pure_split_goal_3 : minimum_waiting_with_workspace_partial_solve_wit_50_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  repeat rewrite Z.sub_0_r.
  match goal with
  | H : HullCoefficientsBounded _ _ _ |- _ =>
      unfold HullCoefficientsBounded in H;
      pose proof (H (head + 1) ltac:(lia)) as [[Hlo Hhi] [Hb0 Hbhi]]
  end.
  lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_50_pure_split_goal_4 : minimum_waiting_with_workspace_partial_solve_wit_50_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  repeat rewrite Z.sub_0_r.
  match goal with
  | H : HullCoefficientsBounded _ _ _ |- _ =>
      unfold HullCoefficientsBounded in H;
      pose proof (H (head + 1) ltac:(lia)) as [[Hlo Hhi] [Hb0 Hbhi]]
  end.
  lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_50_pure : minimum_waiting_with_workspace_partial_solve_wit_50_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_minimum_waiting_with_workspace_partial_solve_wit_50_pure_split_goal_1 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_partial_solve_wit_50_pure_split_goal_2 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_partial_solve_wit_50_pure_split_goal_3 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_partial_solve_wit_50_pure_split_goal_4 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_51_pure_split_goal_1 : minimum_waiting_with_workspace_partial_solve_wit_51_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  repeat rewrite Z.sub_0_r.
  match goal with
  | H : HullCoefficientsBounded _ _ _ |- _ =>
      unfold HullCoefficientsBounded in H;
      pose proof (H (head + 1) ltac:(lia)) as [[Hlo Hhi] [Hb0 Hbhi]]
  end.
  lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_51_pure_split_goal_2 : minimum_waiting_with_workspace_partial_solve_wit_51_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  repeat rewrite Z.sub_0_r.
  match goal with
  | H : HullCoefficientsBounded _ _ _ |- _ =>
      unfold HullCoefficientsBounded in H;
      pose proof (H (head + 1) ltac:(lia)) as [[Hlo Hhi] [Hb0 Hbhi]]
  end.
  lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_51_pure_split_goal_3 : minimum_waiting_with_workspace_partial_solve_wit_51_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  repeat rewrite Z.sub_0_r.
  match goal with
  | H : HullCoefficientsBounded _ _ _ |- _ =>
      unfold HullCoefficientsBounded in H;
      pose proof (H (head + 1) ltac:(lia)) as [[Hlo Hhi] [Hb0 Hbhi]]
  end.
  lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_51_pure_split_goal_4 : minimum_waiting_with_workspace_partial_solve_wit_51_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  repeat rewrite Z.sub_0_r.
  match goal with
  | H : HullCoefficientsBounded _ _ _ |- _ =>
      unfold HullCoefficientsBounded in H;
      pose proof (H (head + 1) ltac:(lia)) as [[Hlo Hhi] [Hb0 Hbhi]]
  end.
  lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_51_pure : minimum_waiting_with_workspace_partial_solve_wit_51_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_minimum_waiting_with_workspace_partial_solve_wit_51_pure_split_goal_1 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_partial_solve_wit_51_pure_split_goal_2 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_partial_solve_wit_51_pure_split_goal_3 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_partial_solve_wit_51_pure_split_goal_4 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_55_pure_split_goal_1 : minimum_waiting_with_workspace_partial_solve_wit_55_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  try rewrite Z.sub_0_r.
  unfold HullCoefficientsBounded in PreH68.
  pose proof (PreH68 head ltac:(lia)) as Hcoefficient.
  tauto.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_55_pure_split_goal_2 : minimum_waiting_with_workspace_partial_solve_wit_55_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  try rewrite Z.sub_0_r.
  unfold HullCoefficientsBounded in PreH68.
  pose proof (PreH68 head ltac:(lia)) as Hcoefficient.
  tauto.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_55_pure_split_goal_3 : minimum_waiting_with_workspace_partial_solve_wit_55_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  try rewrite Z.sub_0_r.
  unfold HullCoefficientsBounded in PreH68.
  pose proof (PreH68 head ltac:(lia)) as Hcoefficient.
  tauto.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_55_pure_split_goal_4 : minimum_waiting_with_workspace_partial_solve_wit_55_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  try rewrite Z.sub_0_r.
  unfold HullCoefficientsBounded in PreH68.
  pose proof (PreH68 head ltac:(lia)) as Hcoefficient.
  tauto.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_55_pure : minimum_waiting_with_workspace_partial_solve_wit_55_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_minimum_waiting_with_workspace_partial_solve_wit_55_pure_split_goal_1 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_partial_solve_wit_55_pure_split_goal_2 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_partial_solve_wit_55_pure_split_goal_3 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_partial_solve_wit_55_pure_split_goal_4 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_60_pure_split_goal_1 : minimum_waiting_with_workspace_partial_solve_wit_60_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold HullCoefficientsBounded in *.
  dump_pre_spatial.
  try rewrite Z.sub_0_r.
  match goal with
  | H : forall line_index : Z, 0 <= line_index < tail -> _ |- _ =>
      pose proof (H head ltac:(lia)) as Hcoefficient
  end.
  tauto.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_60_pure_split_goal_2 : minimum_waiting_with_workspace_partial_solve_wit_60_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold HullCoefficientsBounded in *.
  dump_pre_spatial.
  try rewrite Z.sub_0_r.
  match goal with
  | H : forall line_index : Z, 0 <= line_index < tail -> _ |- _ =>
      pose proof (H head ltac:(lia)) as Hcoefficient
  end.
  tauto.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_60_pure_split_goal_3 : minimum_waiting_with_workspace_partial_solve_wit_60_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold HullCoefficientsBounded in *.
  dump_pre_spatial.
  try rewrite Z.sub_0_r.
  match goal with
  | H : forall line_index : Z, 0 <= line_index < tail -> _ |- _ =>
      pose proof (H head ltac:(lia)) as Hcoefficient
  end.
  tauto.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_60_pure_split_goal_4 : minimum_waiting_with_workspace_partial_solve_wit_60_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold HullCoefficientsBounded in *.
  dump_pre_spatial.
  try rewrite Z.sub_0_r.
  match goal with
  | H : forall line_index : Z, 0 <= line_index < tail -> _ |- _ =>
      pose proof (H head ltac:(lia)) as Hcoefficient
  end.
  tauto.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_60_pure : minimum_waiting_with_workspace_partial_solve_wit_60_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_minimum_waiting_with_workspace_partial_solve_wit_60_pure_split_goal_1 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_partial_solve_wit_60_pure_split_goal_2 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_partial_solve_wit_60_pure_split_goal_3 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_partial_solve_wit_60_pure_split_goal_4 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_65_pure_split_goal_1 : minimum_waiting_with_workspace_partial_solve_wit_65_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  try rewrite Z.sub_0_r.
  unfold HullCoefficientsBounded in PreH70.
  pose proof (PreH70 head ltac:(lia)) as Hcoefficient.
  tauto.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_65_pure_split_goal_2 : minimum_waiting_with_workspace_partial_solve_wit_65_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  try rewrite Z.sub_0_r.
  unfold HullCoefficientsBounded in PreH70.
  pose proof (PreH70 head ltac:(lia)) as Hcoefficient.
  tauto.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_65_pure_split_goal_3 : minimum_waiting_with_workspace_partial_solve_wit_65_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  try rewrite Z.sub_0_r.
  unfold HullCoefficientsBounded in PreH70.
  pose proof (PreH70 head ltac:(lia)) as Hcoefficient.
  tauto.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_65_pure_split_goal_4 : minimum_waiting_with_workspace_partial_solve_wit_65_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  try rewrite Z.sub_0_r.
  unfold HullCoefficientsBounded in PreH70.
  pose proof (PreH70 head ltac:(lia)) as Hcoefficient.
  tauto.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_65_pure : minimum_waiting_with_workspace_partial_solve_wit_65_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_minimum_waiting_with_workspace_partial_solve_wit_65_pure_split_goal_1 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_partial_solve_wit_65_pure_split_goal_2 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_partial_solve_wit_65_pure_split_goal_3 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_partial_solve_wit_65_pure_split_goal_4 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_70_pure_split_goal_1 : minimum_waiting_with_workspace_partial_solve_wit_70_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  try rewrite Z.sub_0_r.
  unfold HullCoefficientsBounded in PreH71.
  pose proof (PreH71 head ltac:(lia)) as Hcoefficient.
  tauto.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_70_pure_split_goal_2 : minimum_waiting_with_workspace_partial_solve_wit_70_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  try rewrite Z.sub_0_r.
  unfold HullCoefficientsBounded in PreH71.
  pose proof (PreH71 head ltac:(lia)) as Hcoefficient.
  tauto.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_70_pure_split_goal_3 : minimum_waiting_with_workspace_partial_solve_wit_70_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  try rewrite Z.sub_0_r.
  unfold HullCoefficientsBounded in PreH71.
  pose proof (PreH71 head ltac:(lia)) as Hcoefficient.
  tauto.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_70_pure_split_goal_4 : minimum_waiting_with_workspace_partial_solve_wit_70_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  try rewrite Z.sub_0_r.
  unfold HullCoefficientsBounded in PreH71.
  pose proof (PreH71 head ltac:(lia)) as Hcoefficient.
  tauto.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_partial_solve_wit_70_pure : minimum_waiting_with_workspace_partial_solve_wit_70_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_minimum_waiting_with_workspace_partial_solve_wit_70_pure_split_goal_1 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_partial_solve_wit_70_pure_split_goal_2 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_partial_solve_wit_70_pure_split_goal_3 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_partial_solve_wit_70_pure_split_goal_4 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_safety_wit_44_split_goal_1 : minimum_waiting_with_workspace_safety_wit_44_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  replace (eligible - 0) with eligible in * by lia.
  replace (Znth eligible boarded 0 - 0) with (Znth eligible boarded 0) by lia.
  pose proof (PreH45 eligible ltac:(lia)) as Hcost.
  pose proof (arrival_prefix_bounds__prefix_safety ordered sums n n
    (Znth eligible boarded 0) PreH3 ltac:(lia) ltac:(lia) ltac:(lia)
    PreH21 PreH26) as Hsum.
  lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_safety_wit_44_split_goal_2 : minimum_waiting_with_workspace_safety_wit_44_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  replace (eligible - 0) with eligible in * by lia.
  replace (Znth eligible boarded 0 - 0) with (Znth eligible boarded 0) by lia.
  pose proof (PreH45 eligible ltac:(lia)) as Hcost.
  pose proof (arrival_prefix_bounds__prefix_safety ordered sums n n
    (Znth eligible boarded 0) PreH3 ltac:(lia) ltac:(lia) ltac:(lia)
    PreH21 PreH26) as Hsum.
  lia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_safety_wit_44 : minimum_waiting_with_workspace_safety_wit_44.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_minimum_waiting_with_workspace_safety_wit_44_split_goal_1 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_safety_wit_44_split_goal_2 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_safety_wit_92_split_goal_1 : minimum_waiting_with_workspace_safety_wit_92_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (prefix_bound__query_safety_b ordered sums n passengers
    PreH3 PreH11 ltac:(lia) PreH21 PreH26) as Hsum.
  unfold HullCoefficientsBounded in PreH47.
  pose proof (PreH47 head ltac:(lia)) as Hcoef.
  destruct Hcoef as [[Hslo Hshi] [Hilo Hihi]].
  rewrite Z.sub_0_r in PreH1.
  replace (passengers - 0) with passengers by lia.
  dump_pre_spatial.
  change (time * passengers - Znth passengers sums 0 + retval <= 9223372036854775807).
  clear -Hsum Hslo Hshi Hilo Hihi PreH1 PreH36 PreH37 PreH42 PreH43 PreH11.
  nia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_safety_wit_92_split_goal_2 : minimum_waiting_with_workspace_safety_wit_92_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (prefix_bound__query_safety_b ordered sums n passengers
    PreH3 PreH11 ltac:(lia) PreH21 PreH26) as Hsum.
  unfold HullCoefficientsBounded in PreH47.
  pose proof (PreH47 head ltac:(lia)) as Hcoef.
  destruct Hcoef as [[Hslo Hshi] [Hilo Hihi]].
  rewrite Z.sub_0_r in PreH1.
  replace (passengers - 0) with passengers by lia.
  dump_pre_spatial.
  change (-9223372036854775808 <= time * passengers - Znth passengers sums 0 + retval).
  clear -Hsum Hslo Hshi Hilo Hihi PreH1 PreH36 PreH37 PreH42 PreH43 PreH11.
  nia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_safety_wit_92 : minimum_waiting_with_workspace_safety_wit_92.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_minimum_waiting_with_workspace_safety_wit_92_split_goal_1 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_safety_wit_92_split_goal_2 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_safety_wit_93_split_goal_1 : minimum_waiting_with_workspace_safety_wit_93_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (prefix_bound__query_safety_b ordered sums n passengers
    PreH2 PreH10 ltac:(lia) PreH20 PreH25) as Hsum.
  replace (passengers - 0) with passengers by lia.
  dump_pre_spatial.
  change (time * passengers - Znth passengers sums 0 <= 9223372036854775807).
  clear -Hsum PreH35 PreH36 PreH41 PreH42 PreH10.
  nia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_safety_wit_93_split_goal_2 : minimum_waiting_with_workspace_safety_wit_93_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (prefix_bound__query_safety_b ordered sums n passengers
    PreH2 PreH10 ltac:(lia) PreH20 PreH25) as Hsum.
  replace (passengers - 0) with passengers by lia.
  dump_pre_spatial.
  change (-9223372036854775808 <= time * passengers - Znth passengers sums 0).
  clear -Hsum PreH35 PreH36 PreH41 PreH42 PreH10.
  nia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_safety_wit_93 : minimum_waiting_with_workspace_safety_wit_93.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_minimum_waiting_with_workspace_safety_wit_93_split_goal_1 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_safety_wit_93_split_goal_2 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_safety_wit_95_split_goal_1 : minimum_waiting_with_workspace_safety_wit_95_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (prefix_bound__query_safety_b ordered sums n passengers
    PreH3 PreH11 ltac:(lia) PreH21 PreH26) as Hsum.
  pose proof (PreH46 head ltac:(lia)) as Hcoef.
  destruct Hcoef as [[Hslo Hshi] [Hilo Hihi]].
  rewrite Z.sub_0_r in PreH1.
  replace (passengers - 0) with passengers by lia.
  dump_pre_spatial.
  change (time * passengers - Znth passengers sums 0 + retval <= 9223372036854775807).
  clear -Hsum Hslo Hshi Hilo Hihi PreH1 PreH36 PreH37 PreH42 PreH43 PreH11.
  nia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_safety_wit_95_split_goal_2 : minimum_waiting_with_workspace_safety_wit_95_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (prefix_bound__query_safety_b ordered sums n passengers
    PreH3 PreH11 ltac:(lia) PreH21 PreH26) as Hsum.
  pose proof (PreH46 head ltac:(lia)) as Hcoef.
  destruct Hcoef as [[Hslo Hshi] [Hilo Hihi]].
  rewrite Z.sub_0_r in PreH1.
  replace (passengers - 0) with passengers by lia.
  dump_pre_spatial.
  change (-9223372036854775808 <= time * passengers - Znth passengers sums 0 + retval).
  clear -Hsum Hslo Hshi Hilo Hihi PreH1 PreH36 PreH37 PreH42 PreH43 PreH11.
  nia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_safety_wit_95 : minimum_waiting_with_workspace_safety_wit_95.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_minimum_waiting_with_workspace_safety_wit_95_split_goal_1 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_safety_wit_95_split_goal_2 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_safety_wit_96_split_goal_1 : minimum_waiting_with_workspace_safety_wit_96_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (prefix_bound__query_safety_b ordered sums n passengers
    PreH2 PreH10 ltac:(lia) PreH20 PreH25) as Hsum.
  replace (passengers - 0) with passengers by lia.
  dump_pre_spatial.
  change (time * passengers - Znth passengers sums 0 <= 9223372036854775807).
  clear -Hsum PreH35 PreH36 PreH41 PreH42 PreH10.
  nia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_safety_wit_96_split_goal_2 : minimum_waiting_with_workspace_safety_wit_96_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (prefix_bound__query_safety_b ordered sums n passengers
    PreH2 PreH10 ltac:(lia) PreH20 PreH25) as Hsum.
  replace (passengers - 0) with passengers by lia.
  dump_pre_spatial.
  change (-9223372036854775808 <= time * passengers - Znth passengers sums 0).
  clear -Hsum PreH35 PreH36 PreH41 PreH42 PreH10.
  nia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_safety_wit_96 : minimum_waiting_with_workspace_safety_wit_96.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_minimum_waiting_with_workspace_safety_wit_96_split_goal_1 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_safety_wit_96_split_goal_2 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_safety_wit_98_split_goal_1 : minimum_waiting_with_workspace_safety_wit_98_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  pose proof (prefix_bound__query_safety_b ordered sums n passengers PreH6 PreH14 ltac:(lia) PreH24 PreH29) as Hsum.
  unfold HullCoefficientsBounded in PreH49.
  pose proof (PreH49 head ltac:(lia)) as Hline.
  destruct Hline as [[Hslope_lo Hslope_hi] [Hintercept_lo Hintercept_hi]].
  dump_pre_spatial.
  replace (passengers - 0) with passengers by lia.
  replace (head - 0) with head in * by lia.
  cbn.
  nia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_safety_wit_98_split_goal_2 : minimum_waiting_with_workspace_safety_wit_98_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  pose proof (prefix_bound__query_safety_b ordered sums n passengers PreH6 PreH14 ltac:(lia) PreH24 PreH29) as Hsum.
  unfold HullCoefficientsBounded in PreH49.
  pose proof (PreH49 head ltac:(lia)) as Hline.
  destruct Hline as [[Hslope_lo Hslope_hi] [Hintercept_lo Hintercept_hi]].
  dump_pre_spatial.
  replace (passengers - 0) with passengers by lia.
  replace (head - 0) with head in * by lia.
  cbn.
  nia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_safety_wit_98 : minimum_waiting_with_workspace_safety_wit_98.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_minimum_waiting_with_workspace_safety_wit_98_split_goal_1 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2 retval_3).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_safety_wit_98_split_goal_2 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2 retval_3).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_safety_wit_99_split_goal_1 : minimum_waiting_with_workspace_safety_wit_99_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  pose proof (prefix_bound__query_safety_b ordered sums n passengers PreH5 PreH13 ltac:(lia) PreH23 PreH28) as Hsum.
  dump_pre_spatial.
  replace (passengers - 0) with passengers by lia.
  cbn.
  nia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_safety_wit_99_split_goal_2 : minimum_waiting_with_workspace_safety_wit_99_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  pose proof (prefix_bound__query_safety_b ordered sums n passengers PreH5 PreH13 ltac:(lia) PreH23 PreH28) as Hsum.
  dump_pre_spatial.
  replace (passengers - 0) with passengers by lia.
  cbn.
  nia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_safety_wit_99 : minimum_waiting_with_workspace_safety_wit_99.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_minimum_waiting_with_workspace_safety_wit_99_split_goal_1 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_safety_wit_99_split_goal_2 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_safety_wit_101_split_goal_1 : minimum_waiting_with_workspace_safety_wit_101_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  pose proof (prefix_bound__query_safety_b ordered sums n passengers PreH6 PreH14 ltac:(lia) PreH24 PreH29) as Hsum.
  unfold HullCoefficientsBounded in PreH50.
  pose proof (PreH50 head ltac:(lia)) as Hline.
  destruct Hline as [[HslopeLo HslopeHi] [HinterceptLo HinterceptHi]].
  dump_pre_spatial.
  replace (passengers - 0) with passengers by lia.
  replace (head - 0) with head in * by lia.
  cbn.
  nia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_safety_wit_101_split_goal_2 : minimum_waiting_with_workspace_safety_wit_101_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  pose proof (prefix_bound__query_safety_b ordered sums n passengers PreH6 PreH14 ltac:(lia) PreH24 PreH29) as Hsum.
  unfold HullCoefficientsBounded in PreH50.
  pose proof (PreH50 head ltac:(lia)) as Hline.
  destruct Hline as [[HslopeLo HslopeHi] [HinterceptLo HinterceptHi]].
  dump_pre_spatial.
  replace (passengers - 0) with passengers by lia.
  replace (head - 0) with head in * by lia.
  cbn.
  nia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_safety_wit_101 : minimum_waiting_with_workspace_safety_wit_101.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_minimum_waiting_with_workspace_safety_wit_101_split_goal_1 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2 retval_3).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_safety_wit_101_split_goal_2 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2 retval_3).
Qed.

Lemma proof_of_minimum_waiting_with_workspace_safety_wit_102_split_goal_1 : minimum_waiting_with_workspace_safety_wit_102_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  pose proof (prefix_bound__query_safety_b ordered sums n passengers PreH5 PreH13 ltac:(lia) PreH23 PreH28) as Hsum.
  dump_pre_spatial.
  replace (passengers - 0) with passengers by lia.
  cbn.
  nia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_safety_wit_102_split_goal_2 : minimum_waiting_with_workspace_safety_wit_102_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  pose proof (prefix_bound__query_safety_b ordered sums n passengers PreH5 PreH13 ltac:(lia) PreH23 PreH28) as Hsum.
  dump_pre_spatial.
  replace (passengers - 0) with passengers by lia.
  cbn.
  nia.
Qed.

Lemma proof_of_minimum_waiting_with_workspace_safety_wit_102 : minimum_waiting_with_workspace_safety_wit_102.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_minimum_waiting_with_workspace_safety_wit_102_split_goal_1 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2).
  - Goal_apply (proof_of_minimum_waiting_with_workspace_safety_wit_102_split_goal_2 arrivals n duration arrival times dp prefix_sum served hull_slope hull_intercept ordered sums event_storage costs boarded slopes intercepts count i tail unique answer eligible time head passengers retval retval_2).
Qed.
