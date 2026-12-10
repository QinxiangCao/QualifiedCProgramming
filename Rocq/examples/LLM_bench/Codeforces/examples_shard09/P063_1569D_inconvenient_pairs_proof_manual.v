From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P063_1569D_inconvenient_pairs_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P063_1569D_inconvenient_pairs_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_lib.
Require Import AUXLib.MonotonicList.
Local Open Scope sac.

Lemma proof_of_strip_safety_wit_4_split_goal_1 : strip_safety_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: rewrite Z.quot_div_nonneg by lia.
  all: match goal with
       | |- context [Z.div ?a 2] =>
         pose proof (Z.div_mod a 2 ltac:(lia));
         pose proof (Z.mod_pos_bound a 2 ltac:(lia))
       end.
  all: lia || int_auto.
Qed.

Lemma proof_of_strip_safety_wit_4_split_goal_2 : strip_safety_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: rewrite Z.quot_div_nonneg by lia.
  all: match goal with
       | |- context [Z.div ?a 2] =>
         pose proof (Z.div_mod a 2 ltac:(lia));
         pose proof (Z.mod_pos_bound a 2 ltac:(lia))
       end.
  all: lia || int_auto.
Qed.

Lemma proof_of_strip_safety_wit_4 : strip_safety_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_strip_safety_wit_4_split_goal_1.
  - Goal_apply proof_of_strip_safety_wit_4_split_goal_2.
Qed.

Lemma proof_of_strip_safety_wit_10_split_goal_1 : strip_safety_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: rewrite Z.quot_div_nonneg by lia.
  all: match goal with
       | |- context [Z.div ?a 2] =>
         pose proof (Z.div_mod a 2 ltac:(lia));
         pose proof (Z.mod_pos_bound a 2 ltac:(lia))
       end.
  all: lia || int_auto.
Qed.

Lemma proof_of_strip_safety_wit_10_split_goal_2 : strip_safety_wit_10_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: rewrite Z.quot_div_nonneg by lia.
  all: match goal with
       | |- context [Z.div ?a 2] =>
         pose proof (Z.div_mod a 2 ltac:(lia));
         pose proof (Z.mod_pos_bound a 2 ltac:(lia))
       end.
  all: lia || int_auto.
Qed.

Lemma proof_of_strip_safety_wit_10 : strip_safety_wit_10.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_strip_safety_wit_10_split_goal_1.
  - Goal_apply proof_of_strip_safety_wit_10_split_goal_2.
Qed.

Lemma proof_of_strip_safety_wit_16_split_goal_1 : strip_safety_wit_16_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: rewrite Z.quot_div_nonneg by lia.
  all: match goal with
       | |- context [Z.div ?a 2] =>
         pose proof (Z.div_mod a 2 ltac:(lia));
         pose proof (Z.mod_pos_bound a 2 ltac:(lia))
       end.
  all: lia || int_auto.
Qed.

Lemma proof_of_strip_safety_wit_16_split_goal_2 : strip_safety_wit_16_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: rewrite Z.quot_div_nonneg by lia.
  all: match goal with
       | |- context [Z.div ?a 2] =>
         pose proof (Z.div_mod a 2 ltac:(lia));
         pose proof (Z.mod_pos_bound a 2 ltac:(lia))
       end.
  all: lia || int_auto.
Qed.

Lemma proof_of_strip_safety_wit_16 : strip_safety_wit_16.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_strip_safety_wit_16_split_goal_1.
  - Goal_apply proof_of_strip_safety_wit_16_split_goal_2.
Qed.

Lemma proof_of_strip_entail_wit_2_1 : strip_entail_wit_2_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Left. Left.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try (lia || int_auto).
    all: rewrite Z.quot_div_nonneg by lia.
    all: match goal with
         | |- context [Z.div ?a 2] =>
           pose proof (Z.div_mod a 2 ltac:(lia));
           pose proof (Z.mod_pos_bound a 2 ltac:(lia))
         end.
    all: lia.
Qed.

Lemma proof_of_strip_entail_wit_2_2 : strip_entail_wit_2_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Left. Right.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try (lia || int_auto).
    all: rewrite Z.quot_div_nonneg by lia.
    all: match goal with
         | |- context [Z.div ?a 2] =>
           pose proof (Z.div_mod a 2 ltac:(lia));
           pose proof (Z.mod_pos_bound a 2 ltac:(lia))
         end.
    all: lia.
Qed.

Lemma proof_of_strip_entail_wit_2_3 : strip_entail_wit_2_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Right.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try (lia || int_auto).
    all: rewrite Z.quot_div_nonneg by lia.
    all: match goal with
         | |- context [Z.div ?a 2] =>
           pose proof (Z.div_mod a 2 ltac:(lia));
           pose proof (Z.mod_pos_bound a 2 ltac:(lia))
         end.
    all: lia.
Qed.

Lemma proof_of_strip_entail_wit_3_1 : strip_entail_wit_3_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hmid : lo < lo + (hi - lo + 1) ÷ 2 <= hi).
  { rewrite zdiv_equiv by lia.
    pose proof (Z.div_mod (hi - lo + 1) 2 ltac:(lia)).
    pose proof (Z.mod_pos_bound (hi - lo + 1) 2 ltac:(lia)). lia. }
  Left. Left.

  split_pure_spatial; [cancel | split_pures; dump_pre_spatial; first [assumption | lia]].
Qed.

Lemma proof_of_strip_entail_wit_3_3 : strip_entail_wit_3_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hmid : lo < lo + (hi - lo + 1) ÷ 2 <= hi).
  { rewrite zdiv_equiv by lia.
    pose proof (Z.div_mod (hi - lo + 1) 2 ltac:(lia)).
    pose proof (Z.mod_pos_bound (hi - lo + 1) 2 ltac:(lia)). lia. }
  Right.

  split_pure_spatial; [cancel | split_pures; dump_pre_spatial; first [assumption | lia]].
Qed.

Lemma proof_of_strip_entail_wit_3_4 : strip_entail_wit_3_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hmid : lo < lo + (hi - lo + 1) ÷ 2 <= hi).
  { rewrite zdiv_equiv by lia.
    pose proof (Z.div_mod (hi - lo + 1) 2 ltac:(lia)).
    pose proof (Z.mod_pos_bound (hi - lo + 1) 2 ltac:(lia)). lia. }
  Right.
  replace (lo + (hi - lo + 1) ÷ 2 - 1 + 1) with (lo + (hi - lo + 1) ÷ 2) by lia.
  split_pure_spatial; [cancel | split_pures; dump_pre_spatial; first [assumption | lia]].
Qed.

Lemma proof_of_strip_entail_wit_3_5 : strip_entail_wit_3_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hmid : lo < lo + (hi - lo + 1) ÷ 2 <= hi).
  { rewrite zdiv_equiv by lia.
    pose proof (Z.div_mod (hi - lo + 1) 2 ltac:(lia)).
    pose proof (Z.mod_pos_bound (hi - lo + 1) 2 ltac:(lia)). lia. }
  Right.
  replace (lo + (hi - lo + 1) ÷ 2 - 1 + 1) with (lo + (hi - lo + 1) ÷ 2) by lia.
  split_pure_spatial; [cancel | split_pures; dump_pre_spatial; first [assumption | lia]].
Qed.

Lemma proof_of_strip_entail_wit_3_6 : strip_entail_wit_3_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hmid : lo < lo + (hi - lo + 1) ÷ 2 <= hi).
  { rewrite zdiv_equiv by lia.
    pose proof (Z.div_mod (hi - lo + 1) 2 ltac:(lia)).
    pose proof (Z.mod_pos_bound (hi - lo + 1) 2 ltac:(lia)). lia. }
  Right.
  replace (lo + (hi - lo + 1) ÷ 2 - 1 + 1) with (lo + (hi - lo + 1) ÷ 2) by lia.
  split_pure_spatial; [cancel | split_pures; dump_pre_spatial; first [assumption | lia]].
Qed.

Lemma proof_of_strip_return_wit_1_split_goal_1 : strip_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold StripIndex. left. split; [reflexivity |].
  rewrite <- PreH1. apply SumLib.ZRange.Znth_In_Zlength. lia.
Qed.

Lemma proof_of_strip_return_wit_1 : strip_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_strip_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_strip_return_wit_2_split_goal_1 : strip_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold StripIndex. left. split; [reflexivity |].
  rewrite <- PreH1. apply SumLib.ZRange.Znth_In_Zlength. lia.
Qed.

Lemma proof_of_strip_return_wit_2 : strip_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_strip_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_strip_return_wit_3_split_goal_1 : strip_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold StripIndex. left. split; [reflexivity |].
  rewrite <- PreH1. apply SumLib.ZRange.Znth_In_Zlength. lia.
Qed.

Lemma proof_of_strip_return_wit_3 : strip_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_strip_return_wit_3_split_goal_1.
Qed.

Lemma proof_of_strip_return_wit_4_split_goal_1 : strip_return_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hsame : lo = hi) by lia.
  assert (Hlast : lo <> n - 1).
  { intro Heq. rewrite Heq in PreH1, PreH14.
    rewrite PreH8 in PreH1, PreH14. lia. }
  unfold StripIndex. right. rewrite <- Hsame in PreH15.
  repeat split; lia.
Qed.

Lemma proof_of_strip_return_wit_4 : strip_return_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_strip_return_wit_4_split_goal_1.
Qed.

Lemma proof_of_strip_return_wit_5_split_goal_1 : strip_return_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Heq : lo = n - 1) by lia.
  rewrite Heq in PreH1, PreH14.
  rewrite PreH8 in PreH1, PreH14. exfalso. lia.
Qed.

Lemma proof_of_strip_return_wit_5 : strip_return_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_strip_return_wit_5_split_goal_1.
Qed.

Lemma proof_of_strip_return_wit_6_split_goal_1 : strip_return_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Heq : lo = hi) by lia.
  rewrite Heq in PreH1. exfalso. lia.
Qed.

Lemma proof_of_strip_return_wit_6 : strip_return_wit_6.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_strip_return_wit_6_split_goal_1.
Qed.

Lemma proof_of_item_less_return_wit_1 : item_less_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Left.
  split_pure_spatial; [cancel | split_pures; dump_pre_spatial; unfold ItemLe4; lia].
Qed.

Lemma proof_of_item_less_return_wit_2_split_goal_1 : item_less_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold ItemLe4; lia.
Qed.

Lemma proof_of_item_less_return_wit_2 : item_less_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_item_less_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_item_less_return_wit_3_split_goal_1 : item_less_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold ItemLe4; lia.
Qed.

Lemma proof_of_item_less_return_wit_3 : item_less_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_item_less_return_wit_3_split_goal_1.
Qed.

Lemma proof_of_item_less_return_wit_4_split_goal_1 : item_less_return_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold ItemLe4; lia.
Qed.

Lemma proof_of_item_less_return_wit_4 : item_less_return_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_item_less_return_wit_4_split_goal_1.
Qed.

Lemma proof_of_sift_items_entail_wit_1_split_goal_1 : sift_items_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold SiftChildrenBelowParentItems. left. reflexivity.
Qed.

Lemma proof_of_sift_items_entail_wit_1_split_goal_2 : sift_items_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold ParallelPermutation. apply Permutation_refl.
Qed.

Lemma proof_of_sift_items_entail_wit_1 : sift_items_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sift_items_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_sift_items_entail_wit_1_split_goal_2.
Qed.

Lemma proof_of_sift_items_entail_wit_4_1_split_goal_1 : sift_items_entail_wit_4_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold SelectedLargerChildItems.
  replace (2 * root_2 + 1 + 1) with (2 * root_2 + 2) in * by lia.
  split; [lia|]. split; [lia|]. split; intros; try lia.
  all: rewrite !Znth_combine__count_result by lia;
    unfold ItemLe; simpl; unfold ItemLe4 in *; intuition lia.
Qed.

Lemma proof_of_sift_items_entail_wit_4_1 : sift_items_entail_wit_4_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_sift_items_entail_wit_4_1_split_goal_1.
Qed.

Lemma proof_of_sift_items_entail_wit_4_2_split_goal_1 : sift_items_entail_wit_4_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold SelectedLargerChildItems.
  replace (2 * root_2 + 1 + 1) with (2 * root_2 + 2) in * by lia.
  split; [lia|]. split; [lia|]. split; intros; try lia.
  all: rewrite !Znth_combine__count_result by lia;
    unfold ItemLe; simpl; unfold ItemLe4 in *; intuition lia.
Qed.

Lemma proof_of_sift_items_entail_wit_4_2 : sift_items_entail_wit_4_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_sift_items_entail_wit_4_2_split_goal_1.
Qed.

Lemma proof_of_sift_items_entail_wit_4_3_split_goal_1 : sift_items_entail_wit_4_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold SelectedLargerChildItems.
  replace (2 * root_2 + 1 + 1) with (2 * root_2 + 2) in * by lia.
  split; [lia|]. split; [lia|]. split; intros; try lia.
  all: rewrite !Znth_combine__count_result by lia;
    unfold ItemLe; simpl; unfold ItemLe4 in *; intuition lia.
Qed.

Lemma proof_of_sift_items_entail_wit_4_3 : sift_items_entail_wit_4_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_sift_items_entail_wit_4_3_split_goal_1.
Qed.

Lemma proof_of_sift_items_entail_wit_4_4_split_goal_1 : sift_items_entail_wit_4_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold SelectedLargerChildItems.
  replace (2 * root_2 + 1 + 1) with (2 * root_2 + 2) in * by lia.
  split; [lia|]. split; [lia|]. split; intros; try lia.
  all: rewrite !Znth_combine__count_result by lia;
    unfold ItemLe; simpl; unfold ItemLe4 in *; intuition lia.
Qed.

Lemma proof_of_sift_items_entail_wit_4_4 : sift_items_entail_wit_4_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_sift_items_entail_wit_4_4_split_goal_1.
Qed.

Lemma proof_of_sift_items_entail_wit_5_1_split_goal_1 : sift_items_entail_wit_5_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  etransitivity.
  - apply sublist_two_swap_below_cut__sift_swap; lia.
  - exact PreH22.
Qed.

Lemma proof_of_sift_items_entail_wit_5_1_split_goal_2 : sift_items_entail_wit_5_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  etransitivity.
  - apply sublist_two_swap_below_cut__sift_swap; lia.
  - exact PreH21.
Qed.

Lemma proof_of_sift_items_entail_wit_5_1_split_goal_3 : sift_items_entail_wit_5_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply extraction_frame_two_swap__sift_swap.
  - lia.
  - destruct PreH16 as [[-> | ->] _]; lia.
  - lia.
  - lia.
  - exact PreH20.
Qed.

Lemma proof_of_sift_items_entail_wit_5_1_split_goal_4 : sift_items_entail_wit_5_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold SiftChildrenBelowParentItems.
  right. intros descendant Hdesc Hdesc_hi.
  rewrite combine_two_swap__sift_swap by lia.
  unfold HeapOrderedExceptAtFromItems in PreH18.
  destruct PreH16 as [Hshape [Hchild_hi [Hleft Hright]]].
  eapply (selected_swap_descendant_edge_items__sift_swap
    (combine groups_now keys_now) root root_2 upper child
    descendant); eauto; try lia.
  rewrite Zlength_combine_eq__sift_swap by lia. lia.
Qed.

Lemma proof_of_sift_items_entail_wit_5_1_split_goal_5 : sift_items_entail_wit_5_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold HeapOrderedExceptAtFromItems.
  rewrite combine_two_swap__sift_swap by lia.
  destruct PreH16 as [Hshape [Hchild_hi [Hleft Hright]]].
  assert (Hrise :
    ItemLe (Znth root_2 (combine groups_now keys_now) (0, 0))
           (Znth child (combine groups_now keys_now) (0, 0))).
  {
    unfold ItemLe.
    rewrite !Znth_combine__sift_swap by lia. simpl.
    unfold ItemLe4 in PreH3. exact PreH3.
  }
  assert (Henter : 1 <= root_2 -> root <= (root_2 - 1) / 2 ->
    ItemLe (Znth child (combine groups_now keys_now) (0, 0))
           (Znth ((root_2 - 1) / 2)
             (combine groups_now keys_now) (0, 0))).
  {
    intros Hroot_pos Hparent_lo.
    unfold SiftChildrenBelowParentItems in PreH19.
    destruct PreH19 as [Heq | Hbelow].
    - subst root_2.
      pose proof (heap_parent_bounds_items__sift_swap root ltac:(lia)).
      lia.
    - apply Hbelow; [exact Hshape | exact Hchild_hi].
  }
  unfold HeapOrderedExceptAtFromItems in PreH18.
  eapply (heap_except_after_selected_swap_items__sift_swap
    (combine groups_now keys_now) root root_2 upper child);
    eauto; try lia.
  rewrite Zlength_combine_eq__sift_swap by lia. lia.
Qed.

Lemma proof_of_sift_items_entail_wit_5_1_split_goal_6 : sift_items_entail_wit_5_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply parallel_permutation_two_swap__sift_swap; try assumption; try lia.
  destruct PreH16 as [[-> | ->] _]; lia.
Qed.

Lemma proof_of_sift_items_entail_wit_5_1_split_goal_7 : sift_items_entail_wit_5_1_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH16 as [[-> | ->] _]; lia.
Qed.

Lemma proof_of_sift_items_entail_wit_5_1_split_goal_8 : sift_items_entail_wit_5_1_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite replace_Znth_two_swap_length__sift_swap. exact PreH10.
Qed.

Lemma proof_of_sift_items_entail_wit_5_1_split_goal_9 : sift_items_entail_wit_5_1_split_goal_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite replace_Znth_two_swap_length__sift_swap. exact PreH9.
Qed.

Lemma proof_of_sift_items_entail_wit_5_1 : sift_items_entail_wit_5_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sift_items_entail_wit_5_1_split_goal_1.
  - Goal_apply proof_of_sift_items_entail_wit_5_1_split_goal_2.
  - Goal_apply proof_of_sift_items_entail_wit_5_1_split_goal_3.
  - Goal_apply proof_of_sift_items_entail_wit_5_1_split_goal_4.
  - Goal_apply proof_of_sift_items_entail_wit_5_1_split_goal_5.
  - Goal_apply proof_of_sift_items_entail_wit_5_1_split_goal_6.
  - Goal_apply proof_of_sift_items_entail_wit_5_1_split_goal_7.
  - Goal_apply proof_of_sift_items_entail_wit_5_1_split_goal_8.
  - Goal_apply proof_of_sift_items_entail_wit_5_1_split_goal_9.
Qed.

Lemma proof_of_sift_items_entail_wit_5_2_split_goal_1 : sift_items_entail_wit_5_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  etransitivity.
  - apply sublist_two_swap_below_cut__sift_swap; lia.
  - exact PreH22.
Qed.

Lemma proof_of_sift_items_entail_wit_5_2_split_goal_2 : sift_items_entail_wit_5_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  etransitivity.
  - apply sublist_two_swap_below_cut__sift_swap; lia.
  - exact PreH21.
Qed.

Lemma proof_of_sift_items_entail_wit_5_2_split_goal_3 : sift_items_entail_wit_5_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply extraction_frame_two_swap__sift_swap.
  - lia.
  - destruct PreH16 as [[-> | ->] _]; lia.
  - lia.
  - lia.
  - exact PreH20.
Qed.

Lemma proof_of_sift_items_entail_wit_5_2_split_goal_4 : sift_items_entail_wit_5_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold SiftChildrenBelowParentItems.
  right. intros descendant Hdesc Hdesc_hi.
  rewrite combine_two_swap__sift_swap by lia.
  unfold HeapOrderedExceptAtFromItems in PreH18.
  destruct PreH16 as [Hshape [Hchild_hi [Hleft Hright]]].
  eapply (selected_swap_descendant_edge_items__sift_swap
    (combine groups_now keys_now) root root_2 upper child
    descendant); eauto; try lia.
  rewrite Zlength_combine_eq__sift_swap by lia. lia.
Qed.

Lemma proof_of_sift_items_entail_wit_5_2_split_goal_5 : sift_items_entail_wit_5_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold HeapOrderedExceptAtFromItems.
  rewrite combine_two_swap__sift_swap by lia.
  destruct PreH16 as [Hshape [Hchild_hi [Hleft Hright]]].
  assert (Hrise :
    ItemLe (Znth root_2 (combine groups_now keys_now) (0, 0))
           (Znth child (combine groups_now keys_now) (0, 0))).
  {
    unfold ItemLe.
    rewrite !Znth_combine__sift_swap by lia. simpl.
    unfold ItemLe4 in PreH3. exact PreH3.
  }
  assert (Henter : 1 <= root_2 -> root <= (root_2 - 1) / 2 ->
    ItemLe (Znth child (combine groups_now keys_now) (0, 0))
           (Znth ((root_2 - 1) / 2)
             (combine groups_now keys_now) (0, 0))).
  {
    intros Hroot_pos Hparent_lo.
    unfold SiftChildrenBelowParentItems in PreH19.
    destruct PreH19 as [Heq | Hbelow].
    - subst root_2.
      pose proof (heap_parent_bounds_items__sift_swap root ltac:(lia)).
      lia.
    - apply Hbelow; [exact Hshape | exact Hchild_hi].
  }
  unfold HeapOrderedExceptAtFromItems in PreH18.
  eapply (heap_except_after_selected_swap_items__sift_swap
    (combine groups_now keys_now) root root_2 upper child);
    eauto; try lia.
  rewrite Zlength_combine_eq__sift_swap by lia. lia.
Qed.

Lemma proof_of_sift_items_entail_wit_5_2_split_goal_6 : sift_items_entail_wit_5_2_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply parallel_permutation_two_swap__sift_swap; try assumption; try lia.
  destruct PreH16 as [[-> | ->] _]; lia.
Qed.

Lemma proof_of_sift_items_entail_wit_5_2_split_goal_7 : sift_items_entail_wit_5_2_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH16 as [[-> | ->] _]; lia.
Qed.

Lemma proof_of_sift_items_entail_wit_5_2_split_goal_8 : sift_items_entail_wit_5_2_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite replace_Znth_two_swap_length__sift_swap. exact PreH10.
Qed.

Lemma proof_of_sift_items_entail_wit_5_2_split_goal_9 : sift_items_entail_wit_5_2_split_goal_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite replace_Znth_two_swap_length__sift_swap. exact PreH9.
Qed.

Lemma proof_of_sift_items_entail_wit_5_2 : sift_items_entail_wit_5_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sift_items_entail_wit_5_2_split_goal_1.
  - Goal_apply proof_of_sift_items_entail_wit_5_2_split_goal_2.
  - Goal_apply proof_of_sift_items_entail_wit_5_2_split_goal_3.
  - Goal_apply proof_of_sift_items_entail_wit_5_2_split_goal_4.
  - Goal_apply proof_of_sift_items_entail_wit_5_2_split_goal_5.
  - Goal_apply proof_of_sift_items_entail_wit_5_2_split_goal_6.
  - Goal_apply proof_of_sift_items_entail_wit_5_2_split_goal_7.
  - Goal_apply proof_of_sift_items_entail_wit_5_2_split_goal_8.
  - Goal_apply proof_of_sift_items_entail_wit_5_2_split_goal_9.
Qed.

Lemma proof_of_sift_items_return_wit_1_split_goal_1 : sift_items_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros.
  eapply heap_parents_after_selected_stop_items__sift_exit; eauto; lia.
Qed.

Lemma proof_of_sift_items_return_wit_1 : sift_items_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_sift_items_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_sift_items_return_wit_2_split_goal_1 : sift_items_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros.
  eapply heap_parents_after_leaf_stop_items__sift_exit; eauto; lia.
Qed.

Lemma proof_of_sift_items_return_wit_2 : sift_items_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_sift_items_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_sort_items_safety_wit_1_split_goal_1 : sort_items_safety_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros; try dump_pre_spatial; int_auto; try (rewrite Z.quot_div_nonneg in * by lia; pose proof (Z.div_pos cnt 2 ltac:(lia) ltac:(lia)); pose proof (Z.div_le_upper_bound cnt 2 cnt ltac:(lia) ltac:(lia)); lia).
Qed.

Lemma proof_of_sort_items_safety_wit_1_split_goal_2 : sort_items_safety_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros; try dump_pre_spatial; int_auto; try (rewrite Z.quot_div_nonneg in * by lia; pose proof (Z.div_pos cnt 2 ltac:(lia) ltac:(lia)); pose proof (Z.div_le_upper_bound cnt 2 cnt ltac:(lia) ltac:(lia)); lia).
Qed.

Lemma proof_of_sort_items_safety_wit_1 : sort_items_safety_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_items_safety_wit_1_split_goal_1.
  - Goal_apply proof_of_sort_items_safety_wit_1_split_goal_2.
Qed.

Lemma proof_of_sort_items_entail_wit_1_split_goal_1 : sort_items_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros. unfold HeapParentsFromItems. intros child Hchild Hparent.
  rewrite Z.quot_div_nonneg in Hparent by lia.
  pose proof (Z.div_mod cnt 2 ltac:(lia)).
  pose proof (Z.mod_pos_bound cnt 2 ltac:(lia)).
  pose proof (Z.div_mod (child-1) 2 ltac:(lia)).
  pose proof (Z.mod_pos_bound (child-1) 2 ltac:(lia)). lia.
Qed.

Lemma proof_of_sort_items_entail_wit_1_split_goal_2 : sort_items_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto). intros. unfold ParallelPermutation. apply Permutation_refl.
Qed.

Lemma proof_of_sort_items_entail_wit_1_split_goal_3 : sort_items_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto). intros. rewrite Z.quot_div_nonneg by lia. pose proof (Z.div_pos cnt 2 ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma proof_of_sort_items_entail_wit_1 : sort_items_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_items_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_sort_items_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_sort_items_entail_wit_1_split_goal_3.
Qed.

Lemma proof_of_sort_items_entail_wit_2_split_goal_1 : sort_items_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto). intros. replace (root - 1 + 1) with root by lia. assumption.
Qed.

Lemma proof_of_sort_items_entail_wit_2_split_goal_2 : sort_items_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto). intros. unfold ParallelPermutation in *. eapply Permutation_trans; eassumption.
Qed.

Lemma proof_of_sort_items_entail_wit_2 : sort_items_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_items_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_sort_items_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_sort_items_entail_wit_3_split_goal_1 : sort_items_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto). intros.
  unfold HeapSortItemsState. split; [lia|]. split; [lia|]. split; [assumption|].
  split; [replace 0 with (root + 1) by lia; assumption|]. split.
  - replace (cnt - 1 + 1) with cnt by lia.
    rewrite PreH7, PreH8, !Zsublist_nil by lia. unfold ItemsIncreasing.
    rewrite !Zlength_nil. split; [reflexivity|intros; lia].
  - intros; lia.
Qed.

Lemma proof_of_sort_items_entail_wit_3 : sort_items_entail_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_sort_items_entail_wit_3_split_goal_1.
Qed.

Lemma proof_of_sort_items_entail_wit_4_split_goal_1 : sort_items_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold ExtractionFrameItems.
  repeat rewrite replace_Znth_two_swap_length__sift_swap.
  split.
  - rewrite PreH7, PreH8.
    eapply heap_extract_suffix_items__sort_extract_transition; eauto.
  - rewrite PreH7.
    eapply heap_extract_cross_items__sort_extract_transition; eauto.
Qed.

Lemma proof_of_sort_items_entail_wit_4_split_goal_2 : sort_items_entail_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply heap_extract_except_items__sort_extract_transition; try lia.
  exact (proj1 (proj2 (proj2 (proj2 PreH11)))).
Qed.

Lemma proof_of_sort_items_entail_wit_4_split_goal_3 : sort_items_entail_wit_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply parallel_permutation_two_swap__sift_swap; try lia.
  exact (proj1 (proj2 (proj2 PreH11))).
Qed.

Lemma proof_of_sort_items_entail_wit_4_split_goal_4 : sort_items_entail_wit_4_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite replace_Znth_two_swap_length__sift_swap. assumption.
Qed.

Lemma proof_of_sort_items_entail_wit_4_split_goal_5 : sort_items_entail_wit_4_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite replace_Znth_two_swap_length__sift_swap. assumption.
Qed.

Lemma proof_of_sort_items_entail_wit_4 : sort_items_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_items_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_sort_items_entail_wit_4_split_goal_2.
  - Goal_apply proof_of_sort_items_entail_wit_4_split_goal_3.
  - Goal_apply proof_of_sort_items_entail_wit_4_split_goal_4.
  - Goal_apply proof_of_sort_items_entail_wit_4_split_goal_5.
Qed.

Lemma proof_of_sort_items_entail_wit_5_split_goal_1 : sort_items_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold HeapSortItemsState.
  split; [lia|]. split; [lia|].
  split.
  - unfold ParallelPermutation in *.
    eapply Permutation_trans; [exact PreH17 | exact PreH3].
  - split; [exact PreH4|].
    destruct PreH5 as [Hsuffix Hcross].
    split; [exact Hsuffix|].
    intros p q Hp Hq. apply Hcross; lia.
Qed.

Lemma proof_of_sort_items_entail_wit_5 : sort_items_entail_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_sort_items_entail_wit_5_split_goal_1.
Qed.

Lemma proof_of_sort_items_return_wit_1_split_goal_1 : sort_items_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros. eapply heap_sort_exit__sort_exit; eauto; lia.
Qed.

Lemma proof_of_sort_items_return_wit_1_split_goal_2 : sort_items_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros. unfold HeapSortItemsState in *. tauto.
Qed.

Lemma proof_of_sort_items_return_wit_1 : sort_items_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_items_return_wit_1_split_goal_1.
  - Goal_apply proof_of_sort_items_return_wit_1_split_goal_2.
Qed.

Lemma proof_of_sort_items_partial_solve_wit_1_pure_split_goal_1 : sort_items_partial_solve_wit_1_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto). intros; try dump_pre_spatial; int_auto; try (rewrite Z.quot_div_nonneg in * by lia; pose proof (Z.div_pos cnt 2 ltac:(lia) ltac:(lia)); pose proof (Z.div_le_upper_bound cnt 2 cnt ltac:(lia) ltac:(lia)); lia).
Qed.

Lemma proof_of_sort_items_partial_solve_wit_1_pure_split_goal_2 : sort_items_partial_solve_wit_1_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto). intros; try dump_pre_spatial; int_auto; try (rewrite Z.quot_div_nonneg in * by lia; pose proof (Z.div_pos cnt 2 ltac:(lia) ltac:(lia)); pose proof (Z.div_le_upper_bound cnt 2 cnt ltac:(lia) ltac:(lia)); lia).
Qed.

Lemma proof_of_sort_items_partial_solve_wit_1_pure_split_goal_3 : sort_items_partial_solve_wit_1_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto). intros. dump_pre_spatial.
  unfold HeapOrderedExceptAtFromItems. intros child Hchild Hparent Hneq.
  apply PreH16; lia.
Qed.

Lemma proof_of_sort_items_partial_solve_wit_1_pure_split_goal_4 : sort_items_partial_solve_wit_1_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto). intros. dump_pre_spatial.
  unfold ExtractionFrameItems. replace (cnt - 1 + 1) with cnt by lia.
  split.
  - rewrite PreH11, PreH12, !Zsublist_nil by lia. unfold ItemsIncreasing.
    rewrite !Zlength_nil. split; [reflexivity|intros; lia].
  - intros; lia.
Qed.

Lemma proof_of_sort_items_partial_solve_wit_1_pure : sort_items_partial_solve_wit_1_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_items_partial_solve_wit_1_pure_split_goal_1.
  - Goal_apply proof_of_sort_items_partial_solve_wit_1_pure_split_goal_2.
  - Goal_apply proof_of_sort_items_partial_solve_wit_1_pure_split_goal_3.
  - Goal_apply proof_of_sort_items_partial_solve_wit_1_pure_split_goal_4.
Qed.

Lemma proof_of_sort_items_partial_solve_wit_10_pure_split_goal_1 : sort_items_partial_solve_wit_10_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros. dump_pre_spatial.
  replace (upper - 1 + 1) with upper by lia. assumption.
Qed.

Lemma proof_of_sort_items_partial_solve_wit_10_pure : sort_items_partial_solve_wit_10_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_sort_items_partial_solve_wit_10_pure_split_goal_1.
Qed.

Lemma proof_of_count_pairs_safety_wit_7_split_goal_1 : count_pairs_safety_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hd : 0 <= j - i <= 300000) by lia.
  assert (Hsq : (j - i) * (j - i) <= 300000 * 300000).
  { apply Z.mul_le_mono_nonneg; lia. }
  assert (Hm : 0 <= (j - i) * (j - i - 1) <= 90000000000).
  { destruct (Z.eq_dec (j - i) 0); nia. }
  rewrite Z.quot_div_nonneg by nia.
  pose proof (Z.div_pos ((j - i) * (j - i - 1)) 2 ltac:(lia) ltac:(lia)) as Hlo.
  assert (Hhi : ((j - i) * (j - i - 1)) / 2 <= 45000000000).
  { apply Z.div_le_upper_bound; lia. }
  int_auto; lia.
Qed.

Lemma proof_of_count_pairs_safety_wit_7_split_goal_2 : count_pairs_safety_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hd : 0 <= j - i <= 300000) by lia.
  assert (Hsq : (j - i) * (j - i) <= 300000 * 300000).
  { apply Z.mul_le_mono_nonneg; lia. }
  assert (Hm : 0 <= (j - i) * (j - i - 1) <= 90000000000).
  { destruct (Z.eq_dec (j - i) 0); nia. }
  rewrite Z.quot_div_nonneg by nia.
  pose proof (Z.div_pos ((j - i) * (j - i - 1)) 2 ltac:(lia) ltac:(lia)) as Hlo.
  assert (Hhi : ((j - i) * (j - i - 1)) / 2 <= 45000000000).
  { apply Z.div_le_upper_bound; lia. }
  int_auto; lia.
Qed.

Lemma proof_of_count_pairs_safety_wit_7 : count_pairs_safety_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_pairs_safety_wit_7_split_goal_1.
  - Goal_apply proof_of_count_pairs_safety_wit_7_split_goal_2.
Qed.

Lemma proof_of_count_pairs_safety_wit_13_split_goal_1 : count_pairs_safety_wit_13_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hd : 0 <= j - i <= 300000) by lia.
  assert (Hsq : (j - i) * (j - i) <= 300000 * 300000).
  { apply Z.mul_le_mono_nonneg; lia. }
  assert (Hm : 0 <= (j - i) * (j - i - 1) <= 90000000000).
  { destruct (Z.eq_dec (j - i) 0); nia. }
  rewrite Z.quot_div_nonneg by nia.
  pose proof (Z.div_pos ((j - i) * (j - i - 1)) 2 ltac:(lia) ltac:(lia)) as Hlo.
  assert (Hhi : ((j - i) * (j - i - 1)) / 2 <= 45000000000).
  { apply Z.div_le_upper_bound; lia. }
  int_auto; lia.
Qed.

Lemma proof_of_count_pairs_safety_wit_13_split_goal_2 : count_pairs_safety_wit_13_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hd : 0 <= j - i <= 300000) by lia.
  assert (Hsq : (j - i) * (j - i) <= 300000 * 300000).
  { apply Z.mul_le_mono_nonneg; lia. }
  assert (Hm : 0 <= (j - i) * (j - i - 1) <= 90000000000).
  { destruct (Z.eq_dec (j - i) 0); nia. }
  rewrite Z.quot_div_nonneg by nia.
  pose proof (Z.div_pos ((j - i) * (j - i - 1)) 2 ltac:(lia) ltac:(lia)) as Hlo.
  assert (Hhi : ((j - i) * (j - i - 1)) / 2 <= 45000000000).
  { apply Z.div_le_upper_bound; lia. }
  int_auto; lia.
Qed.

Lemma proof_of_count_pairs_safety_wit_13 : count_pairs_safety_wit_13.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_pairs_safety_wit_13_split_goal_1.
  - Goal_apply proof_of_count_pairs_safety_wit_13_split_goal_2.
Qed.

Lemma proof_of_count_pairs_safety_wit_25_split_goal_1 : count_pairs_safety_wit_25_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hd : 0 <= q - p <= 300000) by lia.
  assert (Hsq : (q - p) * (q - p) <= 300000 * 300000).
  { apply Z.mul_le_mono_nonneg; lia. }
  assert (Hm : 0 <= (q - p) * (q - p - 1) <= 90000000000).
  { destruct (Z.eq_dec (q - p) 0); nia. }
  rewrite Z.quot_div_nonneg by nia.
  pose proof (Z.div_pos ((q - p) * (q - p - 1)) 2 ltac:(lia) ltac:(lia)) as Hlo.
  assert (Hhi : ((q - p) * (q - p - 1)) / 2 <= 45000000000).
  { apply Z.div_le_upper_bound; lia. }
  int_auto; lia.
Qed.

Lemma proof_of_count_pairs_safety_wit_25_split_goal_2 : count_pairs_safety_wit_25_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hd : 0 <= q - p <= 300000) by lia.
  assert (Hsq : (q - p) * (q - p) <= 300000 * 300000).
  { apply Z.mul_le_mono_nonneg; lia. }
  assert (Hm : 0 <= (q - p) * (q - p - 1) <= 90000000000).
  { destruct (Z.eq_dec (q - p) 0); nia. }
  rewrite Z.quot_div_nonneg by nia.
  pose proof (Z.div_pos ((q - p) * (q - p - 1)) 2 ltac:(lia) ltac:(lia)) as Hlo.
  assert (Hhi : ((q - p) * (q - p - 1)) / 2 <= 45000000000).
  { apply Z.div_le_upper_bound; lia. }
  int_auto; lia.
Qed.

Lemma proof_of_count_pairs_safety_wit_25 : count_pairs_safety_wit_25.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_pairs_safety_wit_25_split_goal_1.
  - Goal_apply proof_of_count_pairs_safety_wit_25_split_goal_2.
Qed.

Lemma proof_of_count_pairs_safety_wit_31_split_goal_1 : count_pairs_safety_wit_31_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hd : 0 <= q - p <= 300000) by lia.
  assert (Hsq : (q - p) * (q - p) <= 300000 * 300000).
  { apply Z.mul_le_mono_nonneg; lia. }
  assert (Hm : 0 <= (q - p) * (q - p - 1) <= 90000000000).
  { destruct (Z.eq_dec (q - p) 0); nia. }
  rewrite Z.quot_div_nonneg by nia.
  pose proof (Z.div_pos ((q - p) * (q - p - 1)) 2 ltac:(lia) ltac:(lia)) as Hlo.
  assert (Hhi : ((q - p) * (q - p - 1)) / 2 <= 45000000000).
  { apply Z.div_le_upper_bound; lia. }
  int_auto; lia.
Qed.

Lemma proof_of_count_pairs_safety_wit_31_split_goal_2 : count_pairs_safety_wit_31_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hd : 0 <= q - p <= 300000) by lia.
  assert (Hsq : (q - p) * (q - p) <= 300000 * 300000).
  { apply Z.mul_le_mono_nonneg; lia. }
  assert (Hm : 0 <= (q - p) * (q - p - 1) <= 90000000000).
  { destruct (Z.eq_dec (q - p) 0); nia. }
  rewrite Z.quot_div_nonneg by nia.
  pose proof (Z.div_pos ((q - p) * (q - p - 1)) 2 ltac:(lia) ltac:(lia)) as Hlo.
  assert (Hhi : ((q - p) * (q - p - 1)) / 2 <= 45000000000).
  { apply Z.div_le_upper_bound; lia. }
  int_auto; lia.
Qed.

Lemma proof_of_count_pairs_safety_wit_31 : count_pairs_safety_wit_31.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_pairs_safety_wit_31_split_goal_1.
  - Goal_apply proof_of_count_pairs_safety_wit_31_split_goal_2.
Qed.

Lemma proof_of_count_pairs_entail_wit_1_split_goal_1 : count_pairs_entail_wit_1_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 intros. unfold ValueRunBoundary. auto.
Qed.

Lemma proof_of_count_pairs_entail_wit_1_split_goal_2 : count_pairs_entail_wit_1_split_goal_2.
Proof.
 LLM_pre_process ltac:(lia || int_auto).

Qed.

Lemma proof_of_count_pairs_entail_wit_1 : count_pairs_entail_wit_1.
Proof.
 aggressive_pre_process.
 Goal_apply proof_of_count_pairs_entail_wit_1_split_goal_1.
 Goal_apply proof_of_count_pairs_entail_wit_1_split_goal_2.
Qed.

Lemma proof_of_count_pairs_entail_wit_2_split_goal_1 : count_pairs_entail_wit_2_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 all: unfold SameValueRange; intros; lia.
Qed.

Lemma proof_of_count_pairs_entail_wit_2 : count_pairs_entail_wit_2.
Proof.
 aggressive_pre_process.
 Goal_apply proof_of_count_pairs_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_count_pairs_entail_wit_3_split_goal_1 : count_pairs_entail_wit_3_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 intros. eapply SameValueRange_extend_right__count_group_close; eauto.
Qed.

Lemma proof_of_count_pairs_entail_wit_3 : count_pairs_entail_wit_3.
Proof.
 aggressive_pre_process.
 Goal_apply proof_of_count_pairs_entail_wit_3_split_goal_1.
Qed.

Lemma proof_of_count_pairs_entail_wit_4_1_split_goal_1 : count_pairs_entail_wit_4_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.quot_div_nonneg by nia.
  apply CountGroupPhase_initial__count_group_close; auto; lia.
Qed.

Lemma proof_of_count_pairs_entail_wit_4_1_split_goal_2 : count_pairs_entail_wit_4_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold RangeRunBoundary. left. reflexivity.
Qed.

Lemma proof_of_count_pairs_entail_wit_4_1_split_goal_3 : count_pairs_entail_wit_4_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold ValueRunBoundary. right. left. lia.
Qed.

Lemma proof_of_count_pairs_entail_wit_4_1_split_goal_4 : count_pairs_entail_wit_4_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.quot_div_nonneg by nia.
  eapply PairCountPrefix_plus_run_cap__count_group_close; eauto; lia.
Qed.

Lemma proof_of_count_pairs_entail_wit_4_1_split_goal_5 : count_pairs_entail_wit_4_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.quot_div_nonneg by nia.
  pose proof (choose_two_nonnegative__count_group_close (j - i) ltac:(lia)). lia.
Qed.

Lemma proof_of_count_pairs_entail_wit_4_1 : count_pairs_entail_wit_4_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_pairs_entail_wit_4_1_split_goal_1.
  - Goal_apply proof_of_count_pairs_entail_wit_4_1_split_goal_2.
  - Goal_apply proof_of_count_pairs_entail_wit_4_1_split_goal_3.
  - Goal_apply proof_of_count_pairs_entail_wit_4_1_split_goal_4.
  - Goal_apply proof_of_count_pairs_entail_wit_4_1_split_goal_5.
Qed.

Lemma proof_of_count_pairs_entail_wit_4_2_split_goal_1 : count_pairs_entail_wit_4_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hij : i < j) by (destruct (Z.eq_dec i j); subst; [contradiction | lia]).
  rewrite Z.quot_div_nonneg by nia.
  apply CountGroupPhase_initial__count_group_close; auto; lia.
Qed.

Lemma proof_of_count_pairs_entail_wit_4_2_split_goal_2 : count_pairs_entail_wit_4_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold RangeRunBoundary. left. reflexivity.
Qed.

Lemma proof_of_count_pairs_entail_wit_4_2_split_goal_3 : count_pairs_entail_wit_4_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hij : i < j) by (destruct (Z.eq_dec i j); subst; [contradiction | lia]).
  unfold ValueRunBoundary. right. right. split; [lia |].
  match goal with H : SameValueRange _ _ _ |- _ => specialize (H (j - 1) ltac:(lia)) end.
  congruence.
Qed.

Lemma proof_of_count_pairs_entail_wit_4_2_split_goal_4 : count_pairs_entail_wit_4_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hij : i < j) by (destruct (Z.eq_dec i j); subst; [contradiction | lia]).
  rewrite Z.quot_div_nonneg by nia.
  eapply PairCountPrefix_plus_run_cap__count_group_close; eauto; lia.
Qed.

Lemma proof_of_count_pairs_entail_wit_4_2_split_goal_5 : count_pairs_entail_wit_4_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hij : i < j) by (destruct (Z.eq_dec i j); subst; [contradiction | lia]).
  rewrite Z.quot_div_nonneg by nia.
  pose proof (choose_two_nonnegative__count_group_close (j - i) ltac:(lia)). lia.
Qed.

Lemma proof_of_count_pairs_entail_wit_4_2_split_goal_6 : count_pairs_entail_wit_4_2_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec i j); subst; [contradiction | lia].
Qed.

Lemma proof_of_count_pairs_entail_wit_4_2 : count_pairs_entail_wit_4_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_pairs_entail_wit_4_2_split_goal_1.
  - Goal_apply proof_of_count_pairs_entail_wit_4_2_split_goal_2.
  - Goal_apply proof_of_count_pairs_entail_wit_4_2_split_goal_3.
  - Goal_apply proof_of_count_pairs_entail_wit_4_2_split_goal_4.
  - Goal_apply proof_of_count_pairs_entail_wit_4_2_split_goal_5.
  - Goal_apply proof_of_count_pairs_entail_wit_4_2_split_goal_6.
Qed.

Lemma proof_of_count_pairs_entail_wit_5 : count_pairs_entail_wit_5.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 Right. Exists groups_sorted keys_sorted i j p p g total.
 split_pure_spatial; [repeat progress cancel | split_pures; dump_pre_spatial; try assumption; try lia].
 unfold SameValueRange. intros. lia.
Qed.

Lemma proof_of_count_pairs_entail_wit_6 : count_pairs_entail_wit_6.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 assert (Hr : SameValueRange keys_sorted p (q + 1)) by
   (eapply SameValueRange_extend_right__count_group_close; eauto).
 destruct (Z.eq_dec (q + 1) j).
 - Left. Exists groups_sorted keys_sorted i j p (q+1) g total.
   split_pure_spatial; [repeat progress cancel | split_pures; dump_pre_spatial; try assumption; lia].
 - Right. Exists groups_sorted keys_sorted i j p (q+1) g total.
   split_pure_spatial; [repeat progress cancel | split_pures; dump_pre_spatial; try assumption; lia].
Qed.

Lemma proof_of_count_pairs_entail_wit_7_1_split_goal_1 : count_pairs_entail_wit_7_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst q.
  
  rewrite Z.quot_div_nonneg by nia.
  eapply CountGroupPhase_advance_complete_key_run__count_same_key; eauto; lia.
Qed.

Lemma proof_of_count_pairs_entail_wit_7_1_split_goal_2 : count_pairs_entail_wit_7_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold RangeRunBoundary. right. left. reflexivity.
Qed.

Lemma proof_of_count_pairs_entail_wit_7_1_split_goal_3 : count_pairs_entail_wit_7_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.quot_div_nonneg by nia.
  assert (Hnonneg : 0 <= (j - p) * (j - p - 1) / 2) by (apply Z.div_pos; nia).
  lia.
Qed.

Lemma proof_of_count_pairs_entail_wit_7_1_split_goal_4 : count_pairs_entail_wit_7_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst q.
  rewrite Z.quot_div_nonneg by nia.
  match goal with H : CountGroupPhase ?gs ?ks ?i ?j ?p ?t |- _ =>
    pose proof (CountGroupPhase_advance_complete_key_run__count_same_key
      gs ks i j p j t ltac:(lia) ltac:(lia) ltac:(lia)
      ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption) H) as Hnext;
    exact (CountGroupPhase_nonnegative__count_same_key gs ks i j j _ ltac:(lia) Hnext)
  end.
Qed.

Lemma proof_of_count_pairs_entail_wit_7_1 : count_pairs_entail_wit_7_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_pairs_entail_wit_7_1_split_goal_1.
  - Goal_apply proof_of_count_pairs_entail_wit_7_1_split_goal_2.
  - Goal_apply proof_of_count_pairs_entail_wit_7_1_split_goal_3.
  - Goal_apply proof_of_count_pairs_entail_wit_7_1_split_goal_4.
Qed.

Lemma proof_of_count_pairs_entail_wit_7_2_split_goal_1 : count_pairs_entail_wit_7_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hpq : p < q) by (destruct (Z.eq_dec p q); [subst; contradiction | lia]).
  rewrite Z.quot_div_nonneg by nia.
  eapply CountGroupPhase_advance_complete_key_run__count_same_key; eauto; lia.
Qed.

Lemma proof_of_count_pairs_entail_wit_7_2_split_goal_2 : count_pairs_entail_wit_7_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hpq : p < q) by (destruct (Z.eq_dec p q); [subst; contradiction | lia]).
  unfold RangeRunBoundary. right. right. split; [lia |].
  match goal with H : SameValueRange keys_sorted p q |- _ =>
    unfold SameValueRange in H; rewrite (H (q - 1) ltac:(lia))
  end. congruence.
Qed.

Lemma proof_of_count_pairs_entail_wit_7_2_split_goal_3 : count_pairs_entail_wit_7_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hpq : p < q) by (destruct (Z.eq_dec p q); [subst; contradiction | lia]).
  rewrite Z.quot_div_nonneg by nia.
  assert (Hnonneg : 0 <= (q - p) * (q - p - 1) / 2) by (apply Z.div_pos; nia).
  lia.
Qed.

Lemma proof_of_count_pairs_entail_wit_7_2_split_goal_4 : count_pairs_entail_wit_7_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hpq : p < q) by (destruct (Z.eq_dec p q); [subst; contradiction | lia]).
  rewrite Z.quot_div_nonneg by nia.
  match goal with H : CountGroupPhase ?gs ?ks ?i ?j ?p ?t |- _ =>
    pose proof (CountGroupPhase_advance_complete_key_run__count_same_key
      gs ks i j p q t ltac:(lia) ltac:(lia) ltac:(lia)
      ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption) H) as Hnext;
    exact (CountGroupPhase_nonnegative__count_same_key gs ks i j q _ ltac:(lia) Hnext)
  end.
Qed.

Lemma proof_of_count_pairs_entail_wit_7_2 : count_pairs_entail_wit_7_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_pairs_entail_wit_7_2_split_goal_1.
  - Goal_apply proof_of_count_pairs_entail_wit_7_2_split_goal_2.
  - Goal_apply proof_of_count_pairs_entail_wit_7_2_split_goal_3.
  - Goal_apply proof_of_count_pairs_entail_wit_7_2_split_goal_4.
Qed.

Lemma proof_of_count_pairs_entail_wit_8_split_goal_1 : count_pairs_entail_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (p = j) by lia.
  subst p.
  eapply CountGroupPhase_complete__count_result; eauto; lia.
Qed.

Lemma proof_of_count_pairs_entail_wit_8 : count_pairs_entail_wit_8.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_pairs_entail_wit_8_split_goal_1.
Qed.

Lemma proof_of_count_pairs_return_wit_1_split_goal_1 : count_pairs_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = cnt) by lia.
  subst i.
  eapply (PairCountPrefix_parallel_permutation__count_final
    groups keys groups_sorted keys_sorted cnt total); eauto.
Qed.

Lemma proof_of_count_pairs_return_wit_1 : count_pairs_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_pairs_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_solver_safety_wit_16_split_goal_1 : solver_safety_wit_16_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (Zlength_nonneg vg).
  pose proof (Zlength_nonneg hg).
  pose proof (Zlength_nonneg vg_tail).
  pose proof (Zlength_nonneg hg_tail).
  pose proof (PairCountPrefix_bounds__solver_bounds_safety vg vk nv retval ltac:(lia) PreH8).
  pose proof (PairCountPrefix_bounds__solver_bounds_safety hg hk nh retval_2 ltac:(lia) PreH4).
  dump_pre_spatial.
  cbv [Int64.max_signed Int64.min_signed Int64.half_modulus Int64.modulus Int64.wordsize]; nia.
Qed.

Lemma proof_of_solver_safety_wit_16_split_goal_2 : solver_safety_wit_16_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (Zlength_nonneg vg).
  pose proof (Zlength_nonneg hg).
  pose proof (Zlength_nonneg vg_tail).
  pose proof (Zlength_nonneg hg_tail).
  pose proof (PairCountPrefix_bounds__solver_bounds_safety vg vk nv retval ltac:(lia) PreH8).
  pose proof (PairCountPrefix_bounds__solver_bounds_safety hg hk nh retval_2 ltac:(lia) PreH4).
  dump_pre_spatial.
  cbv [Int64.max_signed Int64.min_signed Int64.half_modulus Int64.modulus Int64.wordsize]; nia.
Qed.

Lemma proof_of_solver_safety_wit_16 : solver_safety_wit_16.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_16_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_16_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (seg_shape_has_list__solver_init : forall x lo hi,
    lo <= hi -> IntArray.seg_shape x lo hi |--
      EX l : list Z, IntArray.seg x lo hi l).
  {
    intros x lo hi Hrange.
    unfold IntArray.seg_shape, IntArray.seg.
    remember (Z.to_nat (hi - lo)) as segment_count eqn:Hn.
    assert (Hdiff : Z.of_nat segment_count = hi - lo).
    { subst segment_count. rewrite Z2Nat.id; lia. }
    clear Hn Hrange.
    revert lo hi Hdiff.
    induction segment_count as [|segment_count IH]; intros lo hi Hdiff; simpl.
    - Intros_p Hlohi.
      Exists (@nil Z).
      simpl.
      split_pure_spatial.
      + cancel emp.
      + split_pures; dump_pre_spatial; auto; lia.
    - Intros a.
      sep_apply_l_atomic (IH (lo + 1) hi ltac:(lia)).
      Intros l.
      Exists (a :: l).
      simpl.
      cancel.
  }

  assert (Hxbounds : StreetCoordinateBounds x_lines).
  { unfold StreetCoordinateBounds. intros i Hi. apply PreH7. lia. }
  assert (Hybounds : StreetCoordinateBounds y_lines).
  { unfold StreetCoordinateBounds. intros i Hi. apply PreH8. lia. }
  assert (Hpbounds : PeopleCoordinateBounds people).
  { unfold PeopleCoordinateBounds. intros i Hi.
    specialize (PreH9 i ltac:(lia)).
    rewrite (Znth_indep people i inhabitant (0, 0)) in PreH9
      by exact Hi.
    destruct PreH9 as [[[Ha Hb] Hc] Hd].
    exact (conj (conj Ha Hb) (conj Hc Hd)). }
  sep_apply_l_atomic (IntArray.full_shape_to_seg_shape va_grp k).
  sep_apply_l_atomic
    (seg_shape_has_list__solver_init va_grp 0 k ltac:(lia)).
  Intros vg_tail.
  sep_apply_l_atomic (IntArray.full_shape_to_seg_shape va_key k).
  sep_apply_l_atomic
    (seg_shape_has_list__solver_init va_key 0 k ltac:(lia)).
  Intros vk_tail.
  sep_apply_l_atomic (IntArray.full_shape_to_seg_shape ha_grp k).
  sep_apply_l_atomic
    (seg_shape_has_list__solver_init ha_grp 0 k ltac:(lia)).
  Intros hg_tail.
  sep_apply_l_atomic (IntArray.full_shape_to_seg_shape ha_key k).
  sep_apply_l_atomic
    (seg_shape_has_list__solver_init ha_key 0 k ltac:(lia)).
  Intros hk_tail.
  prop_apply_p (IntArray.seg_Zlength va_grp 0 k vg_tail).
  Intros_p Hvglen.
  prop_apply_p (IntArray.seg_Zlength va_key 0 k vk_tail).
  Intros_p Hvklen.
  prop_apply_p (IntArray.seg_Zlength ha_grp 0 k hg_tail).
  Intros_p Hhglen.
  prop_apply_p (IntArray.seg_Zlength ha_key 0 k hk_tail).
  Intros_p Hhklen.
  Exists (@nil Z) (@nil Z) (@nil Z) (@nil Z)
    vg_tail vk_tail hg_tail hk_tail.
  split_pure_spatial.
  - rewrite (IntArray.full_empty va_grp 0).
    rewrite (IntArray.full_empty va_key 0).
    rewrite (IntArray.full_empty ha_grp 0).
    rewrite (IntArray.full_empty ha_key 0).
    split_pure_spatial.
    + cancel (IntArray.full xs n x_lines).
      cancel (IntArray.full ys m y_lines).
      cancel (IntArray.full px k person_x).
      cancel (IntArray.full py k person_y).
      cancel (IntArray.seg va_grp 0 k vg_tail).
      cancel (IntArray.seg va_key 0 k vk_tail).
      cancel (IntArray.seg ha_grp 0 k hg_tail).
      cancel (IntArray.seg ha_key 0 k hk_tail).
    + split_pures; dump_pre_spatial; lia.
  - split_pures; dump_pre_spatial;
      try assumption;
      try apply ClassifiedPrefix_nil__solver_init;
      try apply ClassifiedCountsCorrect_nil__solver_init;
      try lia.
    all: rewrite Zlength_nil; reflexivity.
Qed.

Lemma proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hmap := PreH20 p ltac:(lia)). destruct Hmap as [Hx Hy].
  assert (Hvert : VerticalEntry x_lines y_lines
      (Znth p people inhabitant) retval (Znth p person_x 0)).
  { unfold VerticalEntry. rewrite <- Hy. split; [exact PreH3 |].
    split; [lia |]. rewrite Hx. reflexivity. }
  assert (Hmono_y : mono_inc y_lines) by (unfold Pre in PreH16; tauto).
  assert (Hno_h : forall g local_k,
      ~ HorizontalEntry x_lines y_lines
          (Znth p people inhabitant) g local_k).
  { intros g local_k Hh. unfold HorizontalEntry in Hh.
    destruct Hh as [Hminus _]. rewrite <- Hy in Hminus.
    exact (StripIndex_nonnegative_not_minus_one__solver_classify_append
      y_lines (Znth p person_y 0) retval Hmono_y ltac:(lia) PreH3 Hminus). }
  assert (Hperson : Znth p people inhabitant = Znth p people (0, 0)).
  { apply Znth_indep. rewrite <- PreH13. lia. }
  rewrite Hperson in Hvert, Hno_h.
  destruct PreH35 as [Hvenum Hhenum].
  assert (Hprefixnext : ClassifiedPrefix x_lines y_lines people (p + 1)
      (vg ++ retval :: nil) (vk ++ Znth p person_x 0 :: nil) hg hk).
  { split.
    - eapply EnumeratesEntries_append__solver_classify_append.
      + exact Hvenum.
      + lia.
      + exact Hvert.
    - eapply EnumeratesEntries_skip__solver_classify_append; eauto. }
  assert (Hcountnext : ClassifiedCountsCorrect x_lines y_lines people (p + 1)
      (vg ++ retval :: nil) (vk ++ Znth p person_x 0 :: nil) hg hk).
  { eapply ClassifiedCountsCorrect_vertical_extend__classification.
    - exact PreH16.
    - rewrite <- PreH13. lia.
    - split; assumption.
    - exact PreH36.
    - exact Hvert. }
  assert (Hprefixold : ClassifiedPrefix x_lines y_lines people p
      vg vk hg hk) by (split; assumption).
  Exists vg vk hg hk (vg ++ retval :: nil) (vk ++ Znth p person_x 0 :: nil) hg hk (sublist 1 (k - nv) (replace_Znth 0 retval vg_tail)) (sublist 1 (k - nv)
      (replace_Znth 0 (Znth p person_x 0) vk_tail)) hg_tail hk_tail.
  split_pure_spatial.
  - replace (nv - nv) with 0 by lia.
    sep_apply (IntArray.seg_split_to_seg va_grp nv (nv + 1) k
      (replace_Znth 0 retval vg_tail)); try lia.
    sep_apply (IntArray.seg_split_to_seg va_key nv (nv + 1) k
      (replace_Znth 0 (Znth p person_x 0) vk_tail)); try lia.
    assert (Hvgone : sublist 0 1 (replace_Znth 0 retval vg_tail) =
        retval :: nil).
    { pose proof (sublist_single 0 0 (replace_Znth 0 retval vg_tail)
        ltac:(rewrite Zlength_replace_Znth, PreH31; lia)) as Hsingle.
      simpl in Hsingle.
      rewrite Znth_replace_Znth_Same in Hsingle by (rewrite PreH31; lia).
      exact Hsingle. }
    assert (Hvkone : sublist 0 1
        (replace_Znth 0 (Znth p person_x 0) vk_tail) =
        Znth p person_x 0 :: nil).
    { pose proof (sublist_single 0 0
        (replace_Znth 0 (Znth p person_x 0) vk_tail)
        ltac:(rewrite Zlength_replace_Znth, PreH32; lia)) as Hsingle.
      simpl in Hsingle.
      rewrite Znth_replace_Znth_Same in Hsingle by (rewrite PreH32; lia).
      exact Hsingle. }
    replace (nv + 1 - nv) with 1 by lia.
    rewrite Hvgone, Hvkone.
    sep_apply (IntArray.full_to_seg va_grp nv vg).
    sep_apply (IntArray.seg_merge_to_full va_grp 0 nv (nv + 1)
      vg (retval :: nil)); try lia.
    sep_apply (IntArray.full_to_seg va_key nv vk).
    sep_apply (IntArray.seg_merge_to_full va_key 0 nv (nv + 1)
      vk (Znth p person_x 0 :: nil)); try lia.
    replace (va_grp + 0 * sizeof(INT)) with va_grp by lia.
    replace (va_key + 0 * sizeof(INT)) with va_key by lia.
    replace (nv + 1 - 0) with (nv + 1) by lia.
    cancel.
  - split_pures.
    all: dump_pre_spatial.
    all: try assumption; try reflexivity; try lia.
    all: try (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
    all: rewrite Zlength_sublist by
      (rewrite ?Zlength_replace_Znth, ?PreH31, ?PreH32; lia); lia.
Qed.

Lemma proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hmap := PreH21 p ltac:(lia)). destruct Hmap as [Hx Hy].
  assert (Hminus_y : StripIndex y_lines (Znth p person_y 0) (-1)).
  { pose proof PreH4 as Hstrip. unfold StripIndex in Hstrip |- *.
    destruct Hstrip as [[Heq Hin] | [Hbad _]].
    - left. split; [reflexivity | exact Hin].
    - lia. }
  assert (Hhoriz : HorizontalEntry x_lines y_lines
      (Znth p people inhabitant) retval_2 (Znth p person_y 0)).
  { unfold HorizontalEntry. rewrite <- Hy. split; [exact Hminus_y |].
    split; [rewrite <- Hx; exact PreH3 |].
    split; [lia |]. rewrite Hy. reflexivity. }
  assert (Hmono_y : mono_inc y_lines) by (unfold Pre in PreH17; tauto).
  assert (Hno_v : forall g local_k,
      ~ VerticalEntry x_lines y_lines
          (Znth p people inhabitant) g local_k).
  { intros g local_k Hv. unfold VerticalEntry in Hv.
    destruct Hv as [Hstrip [Hg _]]. rewrite <- Hy in Hstrip.
    exact (StripIndex_nonnegative_not_minus_one__solver_classify_append
      y_lines (Znth p person_y 0) g Hmono_y Hg Hstrip Hminus_y). }
  assert (Hperson : Znth p people inhabitant = Znth p people (0, 0)).
  { apply Znth_indep. rewrite <- PreH14. lia. }
  rewrite Hperson in Hhoriz, Hno_v.
  destruct PreH36 as [Hvenum Hhenum].
  assert (Hprefixnext : ClassifiedPrefix x_lines y_lines people (p + 1)
      vg vk (hg ++ retval_2 :: nil) (hk ++ Znth p person_y 0 :: nil)).
  { split.
    - eapply EnumeratesEntries_skip__solver_classify_append; eauto.
    - eapply EnumeratesEntries_append__solver_classify_append.
      + exact Hhenum.
      + lia.
      + exact Hhoriz. }
  assert (Hcountnext : ClassifiedCountsCorrect x_lines y_lines people (p + 1)
      vg vk (hg ++ retval_2 :: nil) (hk ++ Znth p person_y 0 :: nil)).
  { eapply ClassifiedCountsCorrect_horizontal_extend__classification.
    - exact PreH17.
    - rewrite <- PreH14. lia.
    - split; assumption.
    - exact PreH37.
    - exact Hhoriz. }
  assert (Hprefixold : ClassifiedPrefix x_lines y_lines people p
      vg vk hg hk) by (split; assumption).
  Exists vg vk hg hk vg vk (hg ++ retval_2 :: nil) (hk ++ Znth p person_y 0 :: nil) vg_tail vk_tail (sublist 1 (k - nh) (replace_Znth 0 retval_2 hg_tail)) (sublist 1 (k - nh)
      (replace_Znth 0 (Znth p person_y 0) hk_tail)).
  split_pure_spatial.
  - replace (nh - nh) with 0 by lia.
    sep_apply (IntArray.seg_split_to_seg ha_grp nh (nh + 1) k
      (replace_Znth 0 retval_2 hg_tail)); try lia.
    sep_apply (IntArray.seg_split_to_seg ha_key nh (nh + 1) k
      (replace_Znth 0 (Znth p person_y 0) hk_tail)); try lia.
    assert (Hhgone : sublist 0 1 (replace_Znth 0 retval_2 hg_tail) =
        retval_2 :: nil).
    { pose proof (sublist_single 0 0 (replace_Znth 0 retval_2 hg_tail)
        ltac:(rewrite Zlength_replace_Znth, PreH34; lia)) as Hsingle.
      simpl in Hsingle.
      rewrite Znth_replace_Znth_Same in Hsingle by (rewrite PreH34; lia).
      exact Hsingle. }
    assert (Hhkone : sublist 0 1
        (replace_Znth 0 (Znth p person_y 0) hk_tail) =
        Znth p person_y 0 :: nil).
    { pose proof (sublist_single 0 0
        (replace_Znth 0 (Znth p person_y 0) hk_tail)
        ltac:(rewrite Zlength_replace_Znth, PreH35; lia)) as Hsingle.
      simpl in Hsingle.
      rewrite Znth_replace_Znth_Same in Hsingle by (rewrite PreH35; lia).
      exact Hsingle. }
    replace (nh + 1 - nh) with 1 by lia.
    rewrite Hhgone, Hhkone.
    sep_apply (IntArray.full_to_seg ha_grp nh hg).
    sep_apply (IntArray.seg_merge_to_full ha_grp 0 nh (nh + 1)
      hg (retval_2 :: nil)); try lia.
    sep_apply (IntArray.full_to_seg ha_key nh hk).
    sep_apply (IntArray.seg_merge_to_full ha_key 0 nh (nh + 1)
      hk (Znth p person_y 0 :: nil)); try lia.
    replace (ha_grp + 0 * sizeof(INT)) with ha_grp by lia.
    replace (ha_key + 0 * sizeof(INT)) with ha_key by lia.
    replace (nh + 1 - 0) with (nh + 1) by lia.
    cancel.
  - split_pures.
    all: dump_pre_spatial.
    all: try assumption; try reflexivity; try lia.
    all: try (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
    all: rewrite Zlength_sublist by
      (rewrite ?Zlength_replace_Znth, ?PreH34, ?PreH35; lia); lia.
Qed.

Lemma proof_of_solver_entail_wit_2_3_split_goal_1 : solver_entail_wit_2_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hmap := PreH21 p ltac:(lia)). destruct Hmap as [Hx Hy].
  assert (Hxin : In (Znth p person_x 0) x_lines).
  { pose proof PreH3 as Hstrip. unfold StripIndex in Hstrip.
    destruct Hstrip as [[_ Hin] | [Hbad _]]; [exact Hin | lia]. }
  assert (Hyin : In (Znth p person_y 0) y_lines).
  { pose proof PreH4 as Hstrip. unfold StripIndex in Hstrip.
    destruct Hstrip as [[_ Hin] | [Hbad _]]; [exact Hin | lia]. }
  assert (Hperson : Znth p people inhabitant = Znth p people (0, 0)).
  { apply Znth_indep. rewrite <- PreH14. lia. }
  rewrite Hperson in Hx, Hy.
  eapply ClassifiedCountsCorrect_intersection_extend__classification.
  - exact PreH17.
  - rewrite <- PreH14. lia.
  - exact PreH37.
  - rewrite <- Hx. exact Hxin.
  - rewrite <- Hy. exact Hyin.
Qed.

Lemma proof_of_solver_entail_wit_2_3_split_goal_2 : solver_entail_wit_2_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hmap := PreH21 p ltac:(lia)). destruct Hmap as [Hx Hy].
  assert (Hminus_x : StripIndex x_lines (Znth p person_x 0) (-1)).
  { pose proof PreH3 as Hstrip. unfold StripIndex in Hstrip |- *.
    destruct Hstrip as [[_ Hin] | [Hbad _]].
    - left. split; [reflexivity | exact Hin].
    - lia. }
  assert (Hminus_y : StripIndex y_lines (Znth p person_y 0) (-1)).
  { pose proof PreH4 as Hstrip. unfold StripIndex in Hstrip |- *.
    destruct Hstrip as [[_ Hin] | [Hbad _]].
    - left. split; [reflexivity | exact Hin].
    - lia. }
  assert (Hmono_x : mono_inc x_lines) by (unfold Pre in PreH17; tauto).
  assert (Hmono_y : mono_inc y_lines) by (unfold Pre in PreH17; tauto).
  assert (Hno_v : forall g local_k,
      ~ VerticalEntry x_lines y_lines
          (Znth p people inhabitant) g local_k).
  { intros g local_k Hv. unfold VerticalEntry in Hv.
    destruct Hv as [Hstrip [Hg _]]. rewrite <- Hy in Hstrip.
    exact (StripIndex_nonnegative_not_minus_one__solver_classify_append
      y_lines (Znth p person_y 0) g Hmono_y Hg Hstrip Hminus_y). }
  assert (Hno_h : forall g local_k,
      ~ HorizontalEntry x_lines y_lines
          (Znth p people inhabitant) g local_k).
  { intros g local_k Hh. unfold HorizontalEntry in Hh.
    destruct Hh as [_ [Hstrip [Hg _]]]. rewrite <- Hx in Hstrip.
    exact (StripIndex_nonnegative_not_minus_one__solver_classify_append
      x_lines (Znth p person_x 0) g Hmono_x Hg Hstrip Hminus_x). }
  assert (Hperson : Znth p people inhabitant = Znth p people (0, 0)).
  { apply Znth_indep. rewrite <- PreH14. lia. }
  rewrite Hperson in Hno_v, Hno_h.
  destruct PreH36 as [Hvenum Hhenum].
  split.
  - eapply EnumeratesEntries_skip__solver_classify_append; eauto.
  - eapply EnumeratesEntries_skip__solver_classify_append; eauto.
Qed.





Lemma proof_of_solver_entail_wit_2_3 : solver_entail_wit_2_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_2_3_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_2_3_split_goal_2.
Qed.



Lemma proof_of_solver_entail_wit_4_split_goal_1 : solver_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (p = k) by lia. subst p. assumption.
Qed.

Lemma proof_of_solver_entail_wit_4_split_goal_2 : solver_entail_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (p = k) by lia. subst p. assumption.
Qed.





Lemma proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_4_split_goal_2.
Qed.

Lemma proof_of_solver_return_wit_1_split_goal_1 : solver_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold Spec.
  unfold ClassifiedCountsCorrect in PreH34.
  specialize (PreH34 retval retval_2).
  dump_pre_spatial.
  rewrite <- PreH17.
  apply PreH34.
  - rewrite PreH25. exact PreH8.
  - rewrite PreH27. exact PreH4.
Qed.

Lemma proof_of_solver_return_wit_1_split_goal_spatial : solver_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (Zlength_nonneg groups_after) as Hgroups_after_nonneg.
  pose proof (Zlength_nonneg groups_after_2) as Hgroups_after_2_nonneg.
  pose proof (Zlength_nonneg vg_tail) as Hvg_tail_nonneg.
  pose proof (Zlength_nonneg hg_tail) as Hhg_tail_nonneg.
  assert (Hnv : 0 <= nv <= k) by lia.
  assert (Hnh : 0 <= nh <= k) by lia.
  sep_apply_l_atomic (IntArray.full_to_seg va_grp nv groups_after).
  sep_apply_l_atomic (IntArray.seg_merge_to_full va_grp 0 nv k groups_after vg_tail Hnv).
  replace (va_grp + 0 * sizeof(INT)) with va_grp by lia.
  replace (k - 0) with k by lia.
  sep_apply_l_atomic (IntArray.full_to_full_shape va_grp k (groups_after ++ vg_tail)).
  sep_apply_l_atomic (IntArray.full_to_seg va_key nv keys_after).
  sep_apply_l_atomic (IntArray.seg_merge_to_full va_key 0 nv k keys_after vk_tail Hnv).
  replace (va_key + 0 * sizeof(INT)) with va_key by lia.
  replace (k - 0) with k by lia.
  sep_apply_l_atomic (IntArray.full_to_full_shape va_key k (keys_after ++ vk_tail)).
  sep_apply_l_atomic (IntArray.full_to_seg ha_grp nh groups_after_2).
  sep_apply_l_atomic (IntArray.seg_merge_to_full ha_grp 0 nh k groups_after_2 hg_tail Hnh).
  replace (ha_grp + 0 * sizeof(INT)) with ha_grp by lia.
  replace (k - 0) with k by lia.
  sep_apply_l_atomic (IntArray.full_to_full_shape ha_grp k (groups_after_2 ++ hg_tail)).
  sep_apply_l_atomic (IntArray.full_to_seg ha_key nh keys_after_2).
  sep_apply_l_atomic (IntArray.seg_merge_to_full ha_key 0 nh k keys_after_2 hk_tail Hnh).
  replace (ha_key + 0 * sizeof(INT)) with ha_key by lia.
  replace (k - 0) with k by lia.
  sep_apply_l_atomic (IntArray.full_to_full_shape ha_key k (keys_after_2 ++ hk_tail)).
  cancel.
Qed.

Lemma proof_of_solver_return_wit_1 : solver_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_return_wit_1_split_goal_spatial.
  - Goal_apply proof_of_solver_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_solver_partial_solve_wit_2_pure_split_goal_1 : solver_partial_solve_wit_2_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros.
  dump_pre_spatial.
  unfold Pre in *.
  subst.
  tauto.
Qed.

Lemma proof_of_solver_partial_solve_wit_2_pure_split_goal_2 : solver_partial_solve_wit_2_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros.
  dump_pre_spatial.
  unfold Pre in *.
  subst.
  tauto.
Qed.

Lemma proof_of_solver_partial_solve_wit_2_pure_split_goal_3 : solver_partial_solve_wit_2_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros.
  dump_pre_spatial.
  unfold Pre in *.
  subst.
  tauto.
Qed.

Lemma proof_of_solver_partial_solve_wit_2_pure_split_goal_4 : solver_partial_solve_wit_2_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros.
  dump_pre_spatial.
  pose proof (PreH28 p ltac:(lia)) as Hb.
  pose proof (PreH29 p ltac:(lia)) as Ho.
  rewrite (Znth_indep people p inhabitant (0,0)) in Ho by lia.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_2_pure_split_goal_5 : solver_partial_solve_wit_2_pure_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros.
  dump_pre_spatial.
  pose proof (PreH28 p ltac:(lia)) as Hb.
  pose proof (PreH29 p ltac:(lia)) as Ho.
  rewrite (Znth_indep people p inhabitant (0,0)) in Ho by lia.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_2_pure : solver_partial_solve_wit_2_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_2_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_2_pure_split_goal_2.
  - Goal_apply proof_of_solver_partial_solve_wit_2_pure_split_goal_3.
  - Goal_apply proof_of_solver_partial_solve_wit_2_pure_split_goal_4.
  - Goal_apply proof_of_solver_partial_solve_wit_2_pure_split_goal_5.
Qed.

Lemma proof_of_solver_partial_solve_wit_4_pure_split_goal_1 : solver_partial_solve_wit_4_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros.
  dump_pre_spatial.
  unfold Pre in *.
  subst.
  tauto.
Qed.

Lemma proof_of_solver_partial_solve_wit_4_pure_split_goal_2 : solver_partial_solve_wit_4_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros.
  dump_pre_spatial.
  unfold Pre in *.
  subst.
  tauto.
Qed.

Lemma proof_of_solver_partial_solve_wit_4_pure_split_goal_3 : solver_partial_solve_wit_4_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros.
  dump_pre_spatial.
  unfold Pre in *.
  subst.
  tauto.
Qed.

Lemma proof_of_solver_partial_solve_wit_4_pure_split_goal_4 : solver_partial_solve_wit_4_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros.
  dump_pre_spatial.
  pose proof (PreH31 p ltac:(lia)) as Hb.
  pose proof (PreH32 p ltac:(lia)) as Ho.
  rewrite (Znth_indep people p inhabitant (0,0)) in Ho by lia.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_4_pure_split_goal_5 : solver_partial_solve_wit_4_pure_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros.
  dump_pre_spatial.
  pose proof (PreH31 p ltac:(lia)) as Hb.
  pose proof (PreH32 p ltac:(lia)) as Ho.
  rewrite (Znth_indep people p inhabitant (0,0)) in Ho by lia.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_4_pure : solver_partial_solve_wit_4_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_4_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_4_pure_split_goal_2.
  - Goal_apply proof_of_solver_partial_solve_wit_4_pure_split_goal_3.
  - Goal_apply proof_of_solver_partial_solve_wit_4_pure_split_goal_4.
  - Goal_apply proof_of_solver_partial_solve_wit_4_pure_split_goal_5.
Qed.

Lemma proof_of_solver_partial_solve_wit_11_pure_split_goal_1 : solver_partial_solve_wit_11_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (Zlength_nonneg vg).
  pose proof (Zlength_nonneg hg).
  pose proof (Zlength_nonneg vg_tail).
  pose proof (Zlength_nonneg hg_tail).
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_11_pure_split_goal_2 : solver_partial_solve_wit_11_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (Zlength_nonneg vg).
  pose proof (Zlength_nonneg hg).
  pose proof (Zlength_nonneg vg_tail).
  pose proof (Zlength_nonneg hg_tail).
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_11_pure : solver_partial_solve_wit_11_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_11_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_11_pure_split_goal_2.
Qed.

Lemma proof_of_solver_partial_solve_wit_12_pure_split_goal_1 : solver_partial_solve_wit_12_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (Zlength_nonneg groups_after).
  pose proof (Zlength_nonneg hg).
  pose proof (Zlength_nonneg vg_tail).
  pose proof (Zlength_nonneg hg_tail).
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_12_pure_split_goal_2 : solver_partial_solve_wit_12_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (Zlength_nonneg groups_after).
  pose proof (Zlength_nonneg hg).
  pose proof (Zlength_nonneg vg_tail).
  pose proof (Zlength_nonneg hg_tail).
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_12_pure : solver_partial_solve_wit_12_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_12_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_12_pure_split_goal_2.
Qed.

