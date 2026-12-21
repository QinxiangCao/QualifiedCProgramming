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
From SimpleC.EE.LLM_bench.NOIP.y2018.P5020.caoshuyuan Require Import money_c_program money_goal.
From SimpleC.EE.LLM_bench.NOIP.y2018.P5020.caoshuyuan Require Import money_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2018.P5020.caoshuyuan.money_lib.
Local Open Scope sac.

Lemma proof_of_swap_return_wit_1_split_goal_1 : swap_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Zlength_replace_Znth. lia.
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
  rewrite <- PreH12.
  destruct (Z.eq_dec k j) as [Heq | Hneq].
  - subst k. rewrite Znth_replace_Znth_Same by (rewrite Zlength_replace_Znth; lia).
    apply PreH21. lia.
  - rewrite !Znth_replace_Znth_Diff by (repeat rewrite Zlength_replace_Znth; lia).
    apply PreH21. lia.
Qed.

Lemma proof_of_partition_entail_wit_2_1_split_goal_2 : partition_entail_wit_2_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite <- PreH12.
  destruct (Z.eq_dec k j) as [Heq | Hneq].
  - subst k. rewrite Znth_replace_Znth_Same by (rewrite Zlength_replace_Znth; lia).
    assert (i + 1 = j) as Hij by lia. rewrite Hij. exact PreH3.
  - rewrite Znth_replace_Znth_Diff by (repeat rewrite Zlength_replace_Znth; lia).
    destruct (Z.eq_dec k (i + 1)) as [Heq | Hneq2].
    + subst k. rewrite Znth_replace_Znth_Same by lia. exact PreH3.
    + rewrite Znth_replace_Znth_Diff by lia. apply PreH20. lia.
Qed.

Lemma proof_of_partition_entail_wit_2_1_split_goal_3 : partition_entail_wit_2_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply same_outside_range_trans.
  - exact PreH19.
  - apply same_outside_range_swap_inside; lia.
Qed.

Lemma proof_of_partition_entail_wit_2_1_split_goal_4 : partition_entail_wit_2_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply Permutation_trans.
  - exact PreH18.
  - apply lomuto_permutation_swap_Znth; lia.
Qed.

Lemma proof_of_partition_entail_wit_2_1_split_goal_5 : partition_entail_wit_2_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Znth_replace_Znth_Diff.
  2: { rewrite Zlength_replace_Znth. lia. }
  2: { rewrite Zlength_replace_Znth. lia. }
  2: { lia. }
  rewrite Znth_replace_Znth_Diff; try lia.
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
  rewrite <- PreH12.
  apply partitioned_at_after_lomuto_final_swap with (pivot := pivot); try lia.
  - exact PreH19.
  - intros k Hk. apply PreH20. lia.
Qed.

Lemma proof_of_partition_return_wit_1_split_goal_2 : partition_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite <- PreH12.
  eapply same_outside_range_trans.
  - exact PreH18.
  - apply same_outside_range_swap_inside; lia.
Qed.

Lemma proof_of_partition_return_wit_1_split_goal_3 : partition_return_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite <- PreH12.
  eapply Permutation_trans.
  - exact PreH17.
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
  assert (Hpart3 : partitioned_at l1_2 left right retval).
  { eapply partitioned_at_preserved_by_left_local; eauto; lia. }
  assert (Hpart4 : partitioned_at l1_3 left right retval).
  { eapply partitioned_at_preserved_by_right_local; eauto; lia. }
  assert (Hleft4 : range_nondecreasing l1_3 left (retval - 1)).
  { eapply range_nondecreasing_ext_local with (l := l1_2).
    - lia.
    - intros k Hk. apply (proj2 (proj1 (same_outside_range_unfold _ _ _ _) PreH4)); [lia | left; lia].
    - exact PreH11. }
  eapply quicksort_partition_combine_both_sides_local; eauto; lia.
Qed.

Lemma proof_of_quicksort_range_return_wit_1_split_goal_2 : quicksort_range_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply same_outside_range_trans_local; [exact PreH18 |].
  eapply same_outside_range_trans_local.
  - eapply same_outside_range_weaken_local with (left1 := left) (right1 := retval - 1); [lia | lia | exact PreH10].
  - eapply same_outside_range_weaken_local with (left1 := retval + 1) (right1 := right); [lia | lia | exact PreH4].
Qed.

Lemma proof_of_quicksort_range_return_wit_1_split_goal_3 : quicksort_range_return_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply Permutation_trans; [exact PreH17 |].
  eapply Permutation_trans; [exact PreH9 | exact PreH3].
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
  assert (Hpart3 : partitioned_at l1_2 left right retval).
  { eapply partitioned_at_preserved_by_right_local; eauto; lia. }
  eapply quicksort_partition_combine_right_only_local with (p := retval); eauto; lia.
Qed.

Lemma proof_of_quicksort_range_return_wit_2_split_goal_2 : quicksort_range_return_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply same_outside_range_trans_local; [exact PreH13 |].
  eapply same_outside_range_weaken_local with (left1 := retval + 1) (right1 := right); [lia | lia | exact PreH4].
Qed.

Lemma proof_of_quicksort_range_return_wit_2_split_goal_3 : quicksort_range_return_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply Permutation_trans; [exact PreH12 | exact PreH3].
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
  assert (Hpart3 : partitioned_at l1_2 left right retval).
  { eapply partitioned_at_preserved_by_left_local; eauto; lia. }
  eapply quicksort_partition_combine_left_only_local with (p := retval); eauto; lia.
Qed.

Lemma proof_of_quicksort_range_return_wit_3_split_goal_2 : quicksort_range_return_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply same_outside_range_trans_local; [exact PreH13 |].
  eapply same_outside_range_weaken_local with (left1 := left) (right1 := retval - 1); [lia | lia | exact PreH5].
Qed.

Lemma proof_of_quicksort_range_return_wit_3_split_goal_3 : quicksort_range_return_wit_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply Permutation_trans; [exact PreH12 | exact PreH4].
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
  rewrite PreH2. exact PreH5.
Qed.

Lemma proof_of_quicksort_return_wit_1 : quicksort_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_quicksort_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_essential_coins_entail_wit_1_split_goal_1 : essential_coins_entail_wit_1_split_goal_1.
Proof. LLM_pre_process ltac:(lia).
Qed.

Lemma proof_of_essential_coins_entail_wit_1_split_goal_2 : essential_coins_entail_wit_1_split_goal_2.
Proof. LLM_pre_process ltac:(lia). pose proof (money_bounds_permutation__initialization input l1 n ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption) (n - 1) ltac:(lia)). lia.
Qed.

Lemma proof_of_essential_coins_entail_wit_1_split_goal_3 : essential_coins_entail_wit_1_split_goal_3.
Proof. LLM_pre_process ltac:(lia). pose proof (money_bounds_permutation__initialization input l1 n ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption) (n - 1) ltac:(lia)). lia.
Qed.

Lemma proof_of_essential_coins_entail_wit_1_split_goal_4 : essential_coins_entail_wit_1_split_goal_4.
Proof. LLM_pre_process ltac:(lia). pose proof (money_bounds_permutation__initialization input l1 n ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption) (n - 1) ltac:(lia)). lia.
Qed.

Lemma proof_of_essential_coins_entail_wit_1_split_goal_5 : essential_coins_entail_wit_1_split_goal_5.
Proof. LLM_pre_process ltac:(lia). eapply money_bounds_permutation__initialization; eauto.
Qed.

Lemma proof_of_essential_coins_entail_wit_1_split_goal_6 : essential_coins_entail_wit_1_split_goal_6.
Proof. LLM_pre_process ltac:(lia).
Qed.

Lemma proof_of_essential_coins_entail_wit_1 : essential_coins_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_essential_coins_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_essential_coins_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_essential_coins_entail_wit_1_split_goal_3.
  - Goal_apply proof_of_essential_coins_entail_wit_1_split_goal_4.
  - Goal_apply proof_of_essential_coins_entail_wit_1_split_goal_5.
  - Goal_apply proof_of_essential_coins_entail_wit_1_split_goal_6.
Qed.

Lemma proof_of_essential_coins_entail_wit_2_split_goal_1 : essential_coins_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (Z_lt_ge_dec k clear) as [Hlt | Hge].
  - rewrite app_Znth1 by lia. apply PreH16. lia.
  - rewrite app_Znth2 by lia. replace (k - Zlength zeroes) with 0 by lia. reflexivity.
Qed.

Lemma proof_of_essential_coins_entail_wit_2_split_goal_2 : essential_coins_entail_wit_2_split_goal_2.
Proof. LLM_pre_process ltac:(lia). rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_essential_coins_entail_wit_2 : essential_coins_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_essential_coins_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_essential_coins_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_essential_coins_entail_wit_3 : essential_coins_entail_wit_3.
Proof. LLM_pre_process ltac:(lia).
assert (Hclear : clear = limit + 1) by lia.
subst clear.
Exists sorted (replace_Znth 0 1 zeroes).
split_pure_spatial.
- rewrite Hclear.
  unfold UCharArray.full, UCharArray.seg, indexed_full.
  cancel (IntArray.full coins n sorted).
  cancel (UCharArray.undef_seg &( "reachable" ) (limit + 1) 25001).
  cancel (indexed_seg (UCharArray.at_ &( "reachable" )) 0 (limit + 1) (replace_Znth 0 1 zeroes)).
- split_pures; dump_pre_spatial; try assumption; try lia.
  + rewrite Zlength_replace_Znth. exact Hclear.
  + rewrite (Zsublist_nil sorted 0 0) by lia.
    rewrite PreH13. exact minimum_money_empty__initialization.
  + rewrite (Zsublist_nil sorted 0 0) by lia.
    apply money_table_zero_initialized__initialization; try lia.
    intros k Hk. apply PreH16. lia.
Qed.

Lemma proof_of_essential_coins_entail_wit_4_split_goal_1 : essential_coins_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH10.
  pose proof (proj2 (MonotonicList.mono_nondec_iff_increasing sorted) PreH8) as Hmono.
  apply Hmono; lia.
Qed.

Lemma proof_of_essential_coins_entail_wit_4_split_goal_2 : essential_coins_entail_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply (proj1 (PreH9 i ltac:(lia))).
Qed.

Lemma proof_of_essential_coins_entail_wit_4 : essential_coins_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_essential_coins_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_essential_coins_entail_wit_4_split_goal_2.
Qed.

Lemma proof_of_essential_coins_entail_wit_5_split_goal_1 : essential_coins_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite money_prefix_append__minimum_basis by lia.
  rewrite <- PreH14.
  apply money_table_insert_start__minimum_basis; try lia; auto.
  pose proof (money_prefix_bounds__minimum_basis sorted i PreH7 ltac:(lia)
    ltac:(intros k Hk; specialize (PreH8 k ltac:(lia)); lia)) as Hpos.
  eapply Forall_impl; [|exact Hpos]; simpl; tauto.
Qed.

Lemma proof_of_essential_coins_entail_wit_5_split_goal_2 : essential_coins_entail_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite money_prefix_append__minimum_basis by lia.
  rewrite <- PreH14.
  apply minimum_money_fresh__minimum_basis; try lia; auto.
  - rewrite PreH14. apply money_prefix_bounds__minimum_basis; auto; try lia.
    intros k Hk; specialize (PreH8 k ltac:(lia)); lia.
  - intro Hr. destruct PreH20 as [_ Htable].
    apply (proj2 (Htable coin ltac:(lia))) in Hr.
    replace (coin - 0) with coin in PreH21 by lia. contradiction.
Qed.

Lemma proof_of_essential_coins_entail_wit_5 : essential_coins_entail_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_essential_coins_entail_wit_5_split_goal_1.
  - Goal_apply proof_of_essential_coins_entail_wit_5_split_goal_2.
Qed.

Lemma proof_of_essential_coins_entail_wit_6_1_split_goal_1 : essential_coins_entail_wit_6_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MoneyTable in *.
  match goal with H : (forall a, 0 <= a < value -> _) /\ _ |- _ =>
    destruct H as [Hafter Hbefore]
  end.
  split; intros amount Hamount; [lia|apply Hafter; lia].
Qed.

Lemma proof_of_essential_coins_entail_wit_6_1 : essential_coins_entail_wit_6_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_essential_coins_entail_wit_6_1_split_goal_1.
Qed.

Lemma proof_of_essential_coins_entail_wit_6_2_split_goal_1 : essential_coins_entail_wit_6_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hr : MoneyRepresents (sublist 0 i sorted) coin).
  { destruct PreH20 as [_ Htable]. apply (proj1 (Htable coin ltac:(lia))).
    replace (coin - 0) with coin in PreH21 by lia; exact PreH21. }
  rewrite money_prefix_append__minimum_basis by lia. rewrite <- PreH14.
  unfold MoneyTable in *. destruct PreH20 as [Hbefore Hafter]. split.
  - intros a Ha; apply Hbefore in Ha.
    rewrite money_represents_redundant__minimum_basis by exact Hr. exact Ha.
  - intros a Ha; specialize (Hafter a Ha).
    rewrite money_represents_redundant__minimum_basis by exact Hr. exact Hafter.
Qed.

Lemma proof_of_essential_coins_entail_wit_6_2_split_goal_2 : essential_coins_entail_wit_6_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite money_prefix_append__minimum_basis by lia. rewrite <- PreH14.
  apply minimum_money_redundant__minimum_basis; auto.
  destruct PreH20 as [_ Htable]. apply (proj1 (Htable coin ltac:(lia))).
  replace (coin - 0) with coin in PreH21 by lia; exact PreH21.
Qed.

Lemma proof_of_essential_coins_entail_wit_6_2 : essential_coins_entail_wit_6_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_essential_coins_entail_wit_6_2_split_goal_1.
  - Goal_apply proof_of_essential_coins_entail_wit_6_2_split_goal_2.
Qed.

Lemma proof_of_essential_coins_entail_wit_7_1 : essential_coins_entail_wit_7_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hp : sublist 0 (i+1) sorted = sublist 0 i sorted ++ (coin::nil)).
  { rewrite money_prefix_snoc__table_transitions by lia. subst coin; reflexivity. }
  assert (Hstep : MoneyTable (sublist 0 i sorted) (sublist 0 (i+1) sorted)
     (replace_Znth value 1 table) (value+1) limit).
  { rewrite Hp in *.
    eapply money_table_mark_step__table_transitions; [lia|exact PreH1|exact PreH6|exact PreH23|].
    rewrite Z.sub_0_r in PreH24; exact PreH24. }
  Exists sorted (replace_Znth value 1 table).
  split_pure_spatial.
  - unfold UCharArray.full, indexed_full.
    fold (UCharArray.seg &( "reachable" ) 0 (limit+1) (replace_Znth value 1 table)).
    cancel (IntArray.full coins n sorted).
    cancel (UCharArray.undef_seg &( "reachable" ) (limit+1) 25001).
    cancel (UCharArray.seg &( "reachable" ) 0 (limit+1) (replace_Znth value 1 table)).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    rewrite Zlength_replace_Znth; lia.
Qed.

Lemma proof_of_essential_coins_entail_wit_7_2_split_goal_1 : essential_coins_entail_wit_7_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hp : sublist 0 (i+1) sorted = sublist 0 i sorted ++ (coin::nil)).
  { rewrite money_prefix_snoc__table_transitions by lia. subst coin; reflexivity. }
  rewrite Hp in *.
  eapply money_table_skip_step__table_transitions; [lia|exact PreH1|exact PreH23|].
  rewrite Z.sub_0_r in PreH24; exact PreH24.
Qed.

Lemma proof_of_essential_coins_entail_wit_7_2 : essential_coins_entail_wit_7_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_essential_coins_entail_wit_7_2_split_goal_1.
Qed.

Lemma proof_of_essential_coins_return_wit_1_split_goal_1 : essential_coins_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i = n) by lia.
  subst i.
  rewrite <- PreH5 in PreH17.
  pose proof (sublist_app_exact1 sorted (@nil Z)) as Hfull.
  rewrite app_nil_r in Hfull.
  rewrite Hfull in PreH17.
  eapply minimum_money_permutation__final_result; eauto.
Qed.

Lemma proof_of_essential_coins_return_wit_1 : essential_coins_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_essential_coins_return_wit_1_split_goal_1.
Qed.
