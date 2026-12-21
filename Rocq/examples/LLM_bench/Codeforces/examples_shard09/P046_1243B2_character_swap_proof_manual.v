From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P046_1243B2_character_swap_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P046_1243B2_character_swap_c_program.
#[local] Existing Instance P046_1243B2_character_swap_c_program.ProgramCEnv | 0.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P046_1243B2_character_swap_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_lib.
Local Open Scope sac.

Lemma proof_of_solver_safety_wit_4_split_goal_1 : solver_safety_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH5 i ltac:(lia)) as Hchar.
  pose proof (counted_prefix_counter_bound__count_invariants source target counts i
    (Znth i source 0 - 97) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH11) as Hbound.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_4_split_goal_2 : solver_safety_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH5 i ltac:(lia)) as Hchar.
  pose proof (counted_prefix_counter_bound__count_invariants source target counts i
    (Znth i source 0 - 97) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH11) as Hbound.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_4 : solver_safety_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_4_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_4_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_8_split_goal_1 : solver_safety_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH5 i ltac:(lia)) as Hs.
  pose proof (PreH6 i ltac:(lia)) as Ht.
  pose proof (counted_prefix_counter_bound__count_invariants source target counts i
    (Znth i source 0 - 97) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH11) as Hbs.
  pose proof (counted_prefix_counter_bound__count_invariants source target counts i
    (Znth i target 0 - 97) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH11) as Hbt.
  pose proof (proj1 PreH11) as Hlen.
  dump_pre_spatial.
  destruct (Z.eq_dec (Znth i source 0 - 97) (Znth i target 0 - 97)) as [Heq | Hneq].
  - rewrite Heq. rewrite Znth_replace_Znth_Same by lia. lia.
  - rewrite Znth_replace_Znth_Diff by lia. lia.
Qed.

Lemma proof_of_solver_safety_wit_8_split_goal_2 : solver_safety_wit_8_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH5 i ltac:(lia)) as Hs.
  pose proof (PreH6 i ltac:(lia)) as Ht.
  pose proof (counted_prefix_counter_bound__count_invariants source target counts i
    (Znth i source 0 - 97) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH11) as Hbs.
  pose proof (counted_prefix_counter_bound__count_invariants source target counts i
    (Znth i target 0 - 97) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH11) as Hbt.
  pose proof (proj1 PreH11) as Hlen.
  dump_pre_spatial.
  destruct (Z.eq_dec (Znth i source 0 - 97) (Znth i target 0 - 97)) as [Heq | Hneq].
  - rewrite Heq. rewrite Znth_replace_Znth_Same by lia. lia.
  - rewrite Znth_replace_Znth_Diff by lia. lia.
Qed.

Lemma proof_of_solver_safety_wit_8 : solver_safety_wit_8.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_8_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_8_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_1_split_goal_1 : solver_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CountedPrefix.
  split.
  - reflexivity.
  - intros c Hc. cbn [sublist].
    unfold repeat_Z. rewrite Znth_repeat. reflexivity.
Qed.





Lemma proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_2_split_goal_1 : solver_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply counted_prefix_step__count_invariants; try lia; auto.
Qed.

Lemma proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_3_split_goal_1 : solver_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CountsEvenBefore; intros; lia.
Qed.

Lemma proof_of_solver_entail_wit_3_split_goal_2 : solver_entail_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = n) by lia.
  subst i; assumption.
Qed.







Lemma proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_3_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_3_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_4_split_goal_1 : solver_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply (proj2 (combined_parity_from_full_counts__parity_scan
    source target n counts PreH7 PreH8 PreH11)); assumption || lia.
Qed.

Lemma proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_4_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_5_split_goal_1 : solver_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (c = 26) by lia.
  subst c.
  apply (proj1 (combined_parity_from_full_counts__parity_scan
    source target n counts PreH7 PreH8 PreH11)); assumption.
Qed.





Lemma proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_5_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_6_split_goal_1 : solver_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply counts_even_before_succ__parity_scan; try assumption.
  rewrite (counted_prefix_full_count__parity_scan
    source target n counts c PreH7 PreH8 PreH11 ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_6_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_7 : solver_entail_wit_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists source target (@nil (Z * Z)) (@nil Z) (@nil Z) counts.
  split_pure_spatial.
  - rewrite !IntArray.full_empty.
    sep_apply_l_atomic (IntArray.undef_full_to_undef_seg oi (2 * n)).
    sep_apply_l_atomic (IntArray.undef_full_to_undef_seg oj (2 * n)).
    split_pure_spatial; [cancel | split_pures; dump_pre_spatial; reflexivity].
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + rewrite Zlength_nil. reflexivity.
    + apply operation_lists_empty__repair_control.
    + apply repair_state_initial__repair_control. assumption.
Qed.

Lemma proof_of_solver_entail_wit_8 : solver_entail_wit_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists ss tt ops is js counts.
  split_pure_spatial; [repeat progress cancel |].
  split_pures; dump_pre_spatial; try assumption; try lia.
  apply no_value_range_empty__repair_control.
Qed.

Lemma proof_of_solver_entail_wit_9 : solver_entail_wit_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists ss tt ops is js counts.
  split_pure_spatial; [repeat progress cancel |].
  split_pures; dump_pre_spatial; try assumption; try lia.
  apply no_value_range_extend__repair_control; assumption.
Qed.

Lemma proof_of_solver_entail_wit_10 : solver_entail_wit_10.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (j = n) by lia. subst j.
  Exists ss tt ops is js counts.
  split_pure_spatial; [repeat progress cancel |].
  split_pures; dump_pre_spatial; try assumption; try lia.
  apply no_value_range_empty__repair_control.
Qed.

Lemma proof_of_solver_entail_wit_11 : solver_entail_wit_11.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists ss tt ops is js counts.
  split_pure_spatial; [repeat progress cancel |].
  split_pures; dump_pre_spatial; try assumption; try lia.
  apply no_value_range_extend__repair_control; assumption.
Qed.

Lemma proof_of_solver_entail_wit_12_1 : solver_entail_wit_12_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (replace_Znth j
      (Znth i (replace_Znth j (Znth j ss 0) tt) 0)
      (replace_Znth j (Znth j tt 0) ss)) (replace_Znth i
      (Znth j (replace_Znth j (Znth j tt 0) ss) 0)
      (replace_Znth j (Znth j ss 0) tt)) ((ops ++ ((j, j) :: nil)) ++ ((j, i) :: nil)) ((is ++ ((j + 1) :: nil)) ++ ((j + 1) :: nil)) ((js ++ ((j + 1) :: nil)) ++ ((i + 1) :: nil)) counts.
  split_pure_spatial.
  - cancel
      (CharArray.full t n
        (replace_Znth i
          (Znth j (replace_Znth j (Znth j tt 0) ss) 0)
          (replace_Znth j (Znth j ss 0) tt))).
    cancel
      (CharArray.full s n
        (replace_Znth j
          (Znth i (replace_Znth j (Znth j ss 0) tt) 0)
          (replace_Znth j (Znth j tt 0) ss))).
    cancel
      (IntArray.full oi ((m + 1) + 1)
        ((is ++ ((j + 1) :: nil)) ++ ((j + 1) :: nil))).
    cancel (IntArray.undef_seg oi ((m + 1) + 1) (2 * n)).
    cancel
      (IntArray.full oj ((m + 1) + 1)
        ((js ++ ((j + 1) :: nil)) ++ ((i + 1) :: nil))).
    cancel (IntArray.undef_seg oj ((m + 1) + 1) (2 * n)).
    cancel (IntArray.full (&( "cnt" )) 26 counts).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + eapply
        (replace_znth_preserves_char_bounds__repair_transitions
          (replace_Znth j (Znth j tt 0) ss) j
          (Znth i (replace_Znth j (Znth j ss 0) tt) 0) n).
      * rewrite Zlength_replace_Znth__repair_transitions.
        unfold RepairState in PreH22.
        destruct PreH22 as [Hs _]. lia.
      * lia.
      * rewrite Znth_replace_Znth_Diff by
          (unfold RepairState in PreH22;
           destruct PreH22 as [_ [Ht _]]; lia).
        apply PreH8. lia.
      * eapply
          (replace_znth_preserves_char_bounds__repair_transitions
            ss j (Znth j tt 0) n).
        -- unfold RepairState in PreH22.
           destruct PreH22 as [Hs _]. lia.
        -- lia.
        -- apply PreH8. lia.
        -- exact PreH7.
    + eapply
        (replace_znth_preserves_char_bounds__repair_transitions
          (replace_Znth j (Znth j ss 0) tt) i
          (Znth j (replace_Znth j (Znth j tt 0) ss) 0) n).
      * rewrite Zlength_replace_Znth__repair_transitions.
        unfold RepairState in PreH22.
        destruct PreH22 as [_ [Ht _]]. lia.
      * lia.
      * rewrite Znth_replace_Znth_Same by
          (unfold RepairState in PreH22;
           destruct PreH22 as [Hs _]; lia).
        apply PreH8. lia.
      * eapply
          (replace_znth_preserves_char_bounds__repair_transitions
            tt j (Znth j ss 0) n).
        -- unfold RepairState in PreH22.
           destruct PreH22 as [_ [Ht _]]. lia.
        -- lia.
        -- apply PreH7. lia.
        -- exact PreH8.
    + rewrite !Zlength_app, !Zlength_cons, !Zlength_nil. lia.
    + apply operation_lists_append__repair_transitions.
      apply operation_lists_append__repair_transitions.
      exact PreH21.
    + apply repair_state_two_cross_swaps__repair_transitions; try assumption.
      * unfold RepairState in PreH22.
        destruct PreH22 as [Hs [Ht _]]. lia.
      * unfold RepairState in PreH22.
        destruct PreH22 as [Hs _]. lia.
      * unfold RepairState in PreH22.
        destruct PreH22 as [Hs _]. lia.
Qed.

Lemma proof_of_solver_entail_wit_12_2 : solver_entail_wit_12_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists ss tt ops is js counts.
  split_pure_spatial.
  - cancel (CharArray.full t n tt).
    cancel (CharArray.full s n ss).
    cancel (IntArray.full oi m is).
    cancel (IntArray.undef_seg oi m (2 * n)).
    cancel (IntArray.full oj m js).
    cancel (IntArray.undef_seg oj m (2 * n)).
    cancel (IntArray.full (&( "cnt" )) 26 counts).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    apply repair_state_advance_equal__repair_transitions; try assumption.
    unfold RepairState in PreH16.
    destruct PreH16 as [Hs _].
    lia.
Qed.

Lemma proof_of_solver_entail_wit_12_3 : solver_entail_wit_12_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (replace_Znth j (Znth i tt 0) ss) (replace_Znth i (Znth j ss 0) tt) (ops ++ ((j, i) :: nil)) (is ++ ((j + 1) :: nil)) (js ++ ((i + 1) :: nil)) counts.
  split_pure_spatial.
  - cancel
      (CharArray.full t n
        (replace_Znth i (Znth j ss 0) tt)).
    cancel
      (CharArray.full s n
        (replace_Znth j (Znth i tt 0) ss)).
    cancel (IntArray.full oi (m + 1) (is ++ ((j + 1) :: nil))).
    cancel (IntArray.undef_seg oi (m + 1) (2 * n)).
    cancel (IntArray.full oj (m + 1) (js ++ ((i + 1) :: nil))).
    cancel (IntArray.undef_seg oj (m + 1) (2 * n)).
    cancel (IntArray.full (&( "cnt" )) 26 counts).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + eapply
        (replace_znth_preserves_char_bounds__repair_transitions
          ss j (Znth i tt 0) n).
      * unfold RepairState in PreH21.
        destruct PreH21 as [Hs _]. lia.
      * lia.
      * apply PreH8. lia.
      * exact PreH7.
    + eapply
        (replace_znth_preserves_char_bounds__repair_transitions
          tt i (Znth j ss 0) n).
      * unfold RepairState in PreH21.
        destruct PreH21 as [_ [Ht _]]. lia.
      * lia.
      * apply PreH7. lia.
      * exact PreH8.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + apply operation_lists_append__repair_transitions. exact PreH20.
    + apply repair_state_one_cross_swap__repair_transitions; try assumption.
      * unfold RepairState in PreH21.
        destruct PreH21 as [Hs [Ht _]]. lia.
      * unfold RepairState in PreH21.
        destruct PreH21 as [Hs _]. lia.
      * unfold RepairState in PreH21.
        destruct PreH21 as [Hs _]. lia.
Qed.

Lemma proof_of_solver_return_wit_1 : solver_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i = Zlength source) by lia.
  assert (Hsource_target : Zlength source = Zlength target) by lia.
  assert (Hwork : SwapsWork source target ops).
  {
    eapply repair_state_success_swaps_work__final_results; eauto.
  }
  pose proof Hwork as Hwork_bounds.
  unfold SwapsWork in Hwork_bounds.
  destruct Hwork_bounds as (Hwork_bounds & Hwork_trace).
  assert (Hspec : Spec source target (Some ops)).
  {
    unfold Spec. right. exists ops. auto.
  }
  unfold OperationLists in PreH14.
  destruct PreH14 as (Hislen & Hjslen & Hops_lists).
  assert (Hops_lists_default :
    forall q, 0 <= q < Zlength ops ->
      Znth q is 0 = fst (Znth q ops inhabitant) + 1 /\
      Znth q js 0 = snd (Znth q ops inhabitant) + 1).
  {
    intros q Hq.
    rewrite (Znth_indep ops q inhabitant (0, 0) Hq).
    apply Hops_lists. exact Hq.
  }
  subst m.
  Exists (Some ops) ops is js.
  split_pure_spatial.
  - sep_apply_l_atomic (CharArray.full_to_full_shape s n ss).
    sep_apply_l_atomic (CharArray.full_to_full_shape t n tt).
    repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption;
      try exact Hops_lists_default;
      try reflexivity; try lia.
Qed.

Lemma proof_of_solver_return_wit_2 : solver_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof PreH21 as Hrepair.
  unfold RepairState in Hrepair.
  destruct Hrepair as
    (Hslen & Htlen & Hprefix & Hperm & Heven & Htrace & Hops).
  assert (Hj : j = n) by lia.
  assert (Hlengths : Zlength ss = Zlength tt) by lia.
  assert (Hibounds : 0 <= i < Zlength ss) by lia.
  specialize (PreH6 i ltac:(lia)).
  assert (Hv : 97 <= Znth i ss 0 <= 122) by lia.
  assert (Htuf :
    NoValueInRange tt (Znth i ss 0) (i + 1) (Zlength tt)).
  {
    assert (Hjt : Zlength tt = j) by lia.
    rewrite Hjt. exact PreH16.
  }
  assert (Hsuf :
    NoValueInRange ss (Znth i ss 0) (i + 1) (Zlength ss)).
  {
    assert (Hsn : Zlength ss = n) by lia.
    rewrite Hsn. exact PreH15.
  }
  assert (Hti : Znth i tt 0 <> Znth i ss 0).
  { intro Heq. apply PreH14. symmetry. exact Heq. }
  exfalso.
  exact
    (no_match_contradicts_combined_even__final_results
      ss tt i (Znth i ss 0)
      Hlengths Hibounds Hv Hprefix eq_refl Hti Hsuf Htuf Heven).
Qed.

Lemma proof_of_solver_return_wit_3 : solver_return_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hnone : ~ exists ops, SwapsWork source target ops).
  {
    intros (ops & Hwork).
    eapply combined_odd_forbids_swaps_work__final_results; eauto.
  }
  assert (Hspec : Spec source target None).
  {
    unfold Spec. left. auto.
  }
  Exists None (repeat None (Z.to_nat (2 * n))) (repeat None (Z.to_nat (2 * n))).
  split_pure_spatial.
  - sep_apply_l_atomic
      (CharArray.full_to_full_shape s n source).
    sep_apply_l_atomic
      (CharArray.full_to_full_shape t n target).
    sep_apply_l_atomic
      (IntArray.undef_full_to_mixed_full oi (2 * n)).
    sep_apply_l_atomic
      (IntArray.undef_full_to_mixed_full oj (2 * n)).
    repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia.
Qed.

