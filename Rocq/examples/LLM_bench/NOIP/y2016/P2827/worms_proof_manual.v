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
From SimpleC.EE.LLM_bench.NOIP.y2016.P2827 Require Import worms_goal.
From SimpleC.EE.LLM_bench.NOIP.y2016.P2827 Require Import worms_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2016.P2827.worms_lib.
Local Open Scope sac.

Lemma proof_of_sort_worms_safety_wit_6_split_goal_1 : sort_worms_safety_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH15 x (conj PreH12 PreH13)) as Hcount.
  dump_pre_spatial.
  destruct Hcount; int_auto.
Qed.

Lemma proof_of_sort_worms_safety_wit_6_split_goal_2 : sort_worms_safety_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH15 x (conj PreH12 PreH13)) as Hcount.
  dump_pre_spatial.
  destruct Hcount; int_auto.
Qed.

Lemma proof_of_sort_worms_safety_wit_6 : sort_worms_safety_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_worms_safety_wit_6_split_goal_1.
  - Goal_apply proof_of_sort_worms_safety_wit_6_split_goal_2.
Qed.

Lemma proof_of_sort_worms_safety_wit_15_split_goal_1 : sort_worms_safety_wit_15_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH16 value (conj PreH1 PreH2)) as Hcount.
  dump_pre_spatial.
  destruct Hcount; int_auto.
Qed.

Lemma proof_of_sort_worms_safety_wit_15_split_goal_2 : sort_worms_safety_wit_15_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_sort_worms_safety_wit_15 : sort_worms_safety_wit_15.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_worms_safety_wit_15_split_goal_1.
  - Goal_apply proof_of_sort_worms_safety_wit_15_split_goal_2.
Qed.

Lemma proof_of_sort_worms_entail_wit_1_split_goal_1 : sort_worms_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
Qed.

Lemma proof_of_sort_worms_entail_wit_1_split_goal_2 : sort_worms_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(reflexivity).
Qed.

Lemma proof_of_sort_worms_entail_wit_1 : sort_worms_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_worms_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_sort_worms_entail_wit_1_split_goal_2.
Qed.

Lemma proof_of_sort_worms_entail_wit_3 : sort_worms_entail_wit_3.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 assert (Heq : value = maximum + 1) by lia.
 subst value.
 prop_apply_p (IntArray.full_Zlength initial n xs).
 Intros_p Hlen.
 rewrite Heq in *.
 rewrite IntArray.undef_seg_empty.
 Exists fs (maximum + 1) 0.
 split_pure_spatial.
 - unfold IntArray.full, IntArray.seg, indexed_full. repeat progress cancel.
 - split_pures; dump_pre_spatial; try assumption; try lia.
   + unfold WormHistogram. intros x Hx.
     rewrite SumLib.ZRange.sum_Z_range_empty by lia.
     apply PreH10; lia.
   + intros x Hx. rewrite PreH10 by lia. lia.
Qed.

Lemma proof_of_sort_worms_entail_wit_4_split_goal_1 : sort_worms_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  apply (proj2 (PreH6 i ltac:(lia))).
Qed.

Lemma proof_of_sort_worms_entail_wit_4_split_goal_2 : sort_worms_entail_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  apply (proj1 (PreH6 i ltac:(lia))).
Qed.

Lemma proof_of_sort_worms_entail_wit_4 : sort_worms_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_worms_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_sort_worms_entail_wit_4_split_goal_2.
Qed.

Lemma proof_of_sort_worms_entail_wit_5_split_goal_1 : sort_worms_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec x x_2) as [Heq|Hne].
  - subst x_2. rewrite Znth_replace_Znth_Same by lia.
    specialize (PreH16 x ltac:(lia)). lia.
  - rewrite Znth_replace_Znth_Diff by lia.
    specialize (PreH16 x_2 H). lia.
Qed.

Lemma proof_of_sort_worms_entail_wit_5_split_goal_2 : sort_worms_entail_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply worm_histogram_increment__histogram_transition; eauto; lia.
Qed.

Lemma proof_of_sort_worms_entail_wit_5 : sort_worms_entail_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_worms_entail_wit_5_split_goal_1.
  - Goal_apply proof_of_sort_worms_entail_wit_5_split_goal_2.
Qed.

Lemma proof_of_sort_worms_entail_wit_6_split_goal_1 : sort_worms_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  specialize (PreH13 x ltac:(assumption)). lia.
Qed.

Lemma proof_of_sort_worms_entail_wit_6_split_goal_2 : sort_worms_entail_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i = n) by lia.
  unfold WormSortRemaining. exists xs.
  rewrite Zsublist_nil by lia. cbn [app decreasing].
  repeat split.
  - apply Permutation_refl.
  - constructor.
  - apply (proj2 (Forall_Znth (fun x : Z => 0 <= x <= maximum) 0 xs)).
    intros t Ht. apply PreH6. lia.
  - rewrite PreH7, <- Hi. exact PreH12.
Qed.

Lemma proof_of_sort_worms_entail_wit_6 : sort_worms_entail_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_worms_entail_wit_6_split_goal_1.
  - Goal_apply proof_of_sort_worms_entail_wit_6_split_goal_2.
Qed.

Lemma proof_of_sort_worms_entail_wit_8_split_goal_1 : sort_worms_entail_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  destruct PreH14 as [rest [HP [HD [HF [HR [HH HL]]]]]].
  pose proof (HH value ltac:(lia)) as HC.
  rewrite worm_histogram_occurrence__sort_consumption in HC.
  pose proof (Zlength_nonneg rest).
  destruct (Z.eq_dec i n); [|lia].
  assert (rest=nil) as Er.
  { destruct rest; auto. rewrite Zlength_cons in HL. pose proof (Zlength_nonneg rest). lia. }
  subst rest. simpl in HC. lia.
Qed.

Lemma proof_of_sort_worms_entail_wit_8 : sort_worms_entail_wit_8.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_sort_worms_entail_wit_8_split_goal_1.
Qed.

Lemma proof_of_sort_worms_entail_wit_9_split_goal_1 : sort_worms_entail_wit_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (Z.eq_dec value x) as [E|E].
  - subst x. rewrite Znth_replace_Znth_Same by lia.
    specialize (PreH18 value ltac:(lia)). lia.
  - rewrite Znth_replace_Znth_Diff by lia. apply PreH18. lia.
Qed.

Lemma proof_of_sort_worms_entail_wit_9_split_goal_2 : sort_worms_entail_wit_9_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  apply worm_sort_consume__sort_consumption; auto; lia.
Qed.

Lemma proof_of_sort_worms_entail_wit_9 : sort_worms_entail_wit_9.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_worms_entail_wit_9_split_goal_1.
  - Goal_apply proof_of_sort_worms_entail_wit_9_split_goal_2.
Qed.

Lemma proof_of_sort_worms_entail_wit_10_split_goal_1 : sort_worms_entail_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  apply worm_sort_lower__sort_consumption; auto; lia.
Qed.

Lemma proof_of_sort_worms_entail_wit_10 : sort_worms_entail_wit_10.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_sort_worms_entail_wit_10_split_goal_1.
Qed.

Lemma proof_of_sort_worms_return_wit_1_split_goal_1 : sort_worms_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (worm_sort_finish__sort_final xs ys fs i value PreH1
    ltac:(lia) PreH14) as (Hfinish & Hperm & Hdec & Hzero).
  apply Hzero. lia.
Qed.

Lemma proof_of_sort_worms_return_wit_1_split_goal_2 : sort_worms_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (worm_sort_finish__sort_final xs ys fs i value PreH1
    ltac:(lia) PreH14) as (Hfinish & Hperm & Hdec & Hzero).
  assert (Hxs : Forall (fun z => 0 <= z <= maximum) xs).
  { apply (proj2 (Forall_Znth (fun z => 0 <= z <= maximum) 0 xs)).
    intros k Hk. apply PreH8. lia. }
  assert (Hys : Forall (fun z => 0 <= z <= maximum) ys).
  { eapply Permutation_Forall; eauto. }
  apply (proj1 (Forall_Znth (fun z => 0 <= z <= maximum) 0 ys) Hys).
  lia.
Qed.

Lemma proof_of_sort_worms_return_wit_1_split_goal_3 : sort_worms_return_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (worm_sort_finish__sort_final xs ys fs i value PreH1
    ltac:(lia) PreH14) as (Hfinish & Hperm & Hdec & Hzero).
  exact Hdec.
Qed.

Lemma proof_of_sort_worms_return_wit_1_split_goal_4 : sort_worms_return_wit_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (worm_sort_finish__sort_final xs ys fs i value PreH1
    ltac:(lia) PreH14) as (Hfinish & Hperm & Hdec & Hzero).
  exact Hperm.
Qed.

Lemma proof_of_sort_worms_return_wit_1 : sort_worms_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_worms_return_wit_1_split_goal_1.
  - Goal_apply proof_of_sort_worms_return_wit_1_split_goal_2.
  - Goal_apply proof_of_sort_worms_return_wit_1_split_goal_3.
  - Goal_apply proof_of_sort_worms_return_wit_1_split_goal_4.
Qed.

Lemma proof_of_worm_battle_safety_wit_74_split_goal_1 : worm_battle_safety_wit_74_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  assert (Hcount : head0+head1+head2 < Zlength xs+Zlength ls+Zlength rs) by lia.
  pose proof (candidate_ranges__child_safety xs ls rs head0 head1 head2 a b c growth
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hcount PreH12 PreH36)
    as [Ha [Hb Hc]].
  assert (Hlen : 0 <= a+growth <= 1500000000) by (apply Ha; lia).
  pose proof (worm_split_range__child_safety (a+growth) u v Hlen ltac:(lia))
    as [Hcast [Hfirst Hsecond]].
  rewrite Hcast. rewrite signed_last_nbits_eq by (simpl; lia). clear -Hlen Hsecond. lia.
Qed.

Lemma proof_of_worm_battle_safety_wit_74_split_goal_2 : worm_battle_safety_wit_74_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  assert (Hcount : head0+head1+head2 < Zlength xs+Zlength ls+Zlength rs) by lia.
  pose proof (candidate_ranges__child_safety xs ls rs head0 head1 head2 a b c growth
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hcount PreH12 PreH36)
    as [Ha [Hb Hc]].
  assert (Hlen : 0 <= a+growth <= 1500000000) by (apply Ha; lia).
  pose proof (worm_split_range__child_safety (a+growth) u v Hlen ltac:(lia))
    as [Hcast [Hfirst Hsecond]].
  rewrite Hcast. rewrite signed_last_nbits_eq by (simpl; lia). clear -Hlen Hsecond. lia.
Qed.

Lemma proof_of_worm_battle_safety_wit_74 : worm_battle_safety_wit_74.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_worm_battle_safety_wit_74_split_goal_1.
  - Goal_apply proof_of_worm_battle_safety_wit_74_split_goal_2.
Qed.

Lemma proof_of_worm_battle_safety_wit_75_split_goal_1 : worm_battle_safety_wit_75_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  assert (Hcount : head0+head1+head2 < Zlength xs+Zlength ls+Zlength rs) by lia.
  pose proof (candidate_ranges__child_safety xs ls rs head0 head1 head2 a b c growth
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hcount PreH12 PreH36)
    as [Ha [Hb Hc]].
  assert (Hlen : 0 <= a+growth <= 1500000000) by (apply Ha; lia).
  pose proof (worm_split_range__child_safety (a+growth) u v Hlen ltac:(lia))
    as [Hcast [Hfirst Hsecond]].
  rewrite Hcast. rewrite signed_last_nbits_eq by (simpl; lia). clear -Hlen Hsecond. lia.
Qed.

Lemma proof_of_worm_battle_safety_wit_75_split_goal_2 : worm_battle_safety_wit_75_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  assert (Hcount : head0+head1+head2 < Zlength xs+Zlength ls+Zlength rs) by lia.
  pose proof (candidate_ranges__child_safety xs ls rs head0 head1 head2 a b c growth
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hcount PreH12 PreH36)
    as [Ha [Hb Hc]].
  assert (Hlen : 0 <= a+growth <= 1500000000) by (apply Ha; lia).
  pose proof (worm_split_range__child_safety (a+growth) u v Hlen ltac:(lia))
    as [Hcast [Hfirst Hsecond]].
  rewrite Hcast. rewrite signed_last_nbits_eq by (simpl; lia). clear -Hlen Hsecond. lia.
Qed.

Lemma proof_of_worm_battle_safety_wit_75 : worm_battle_safety_wit_75.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_worm_battle_safety_wit_75_split_goal_1.
  - Goal_apply proof_of_worm_battle_safety_wit_75_split_goal_2.
Qed.

Lemma proof_of_worm_battle_safety_wit_76_split_goal_1 : worm_battle_safety_wit_76_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  assert (Hcount : head0+head1+head2 < Zlength xs+Zlength ls+Zlength rs) by lia.
  pose proof (candidate_ranges__child_safety xs ls rs head0 head1 head2 a b c growth
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hcount PreH13 PreH37)
    as [Ha [Hb Hc]].
  assert (Hlen : 0 <= b+growth <= 1500000000) by (apply Hb; lia).
  pose proof (worm_split_range__child_safety (b+growth) u v Hlen ltac:(lia))
    as [Hcast [Hfirst Hsecond]].
  rewrite Hcast. rewrite signed_last_nbits_eq by (simpl; lia). clear -Hlen Hsecond. lia.
Qed.

Lemma proof_of_worm_battle_safety_wit_76_split_goal_2 : worm_battle_safety_wit_76_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  assert (Hcount : head0+head1+head2 < Zlength xs+Zlength ls+Zlength rs) by lia.
  pose proof (candidate_ranges__child_safety xs ls rs head0 head1 head2 a b c growth
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hcount PreH13 PreH37)
    as [Ha [Hb Hc]].
  assert (Hlen : 0 <= b+growth <= 1500000000) by (apply Hb; lia).
  pose proof (worm_split_range__child_safety (b+growth) u v Hlen ltac:(lia))
    as [Hcast [Hfirst Hsecond]].
  rewrite Hcast. rewrite signed_last_nbits_eq by (simpl; lia). clear -Hlen Hsecond. lia.
Qed.

Lemma proof_of_worm_battle_safety_wit_76 : worm_battle_safety_wit_76.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_worm_battle_safety_wit_76_split_goal_1.
  - Goal_apply proof_of_worm_battle_safety_wit_76_split_goal_2.
Qed.

Lemma proof_of_worm_battle_safety_wit_77_split_goal_1 : worm_battle_safety_wit_77_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  assert (Hcount : head0+head1+head2 < Zlength xs+Zlength ls+Zlength rs) by lia.
  pose proof (candidate_ranges__child_safety xs ls rs head0 head1 head2 a b c growth
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hcount PreH13 PreH37)
    as [Ha [Hb Hc]].
  assert (Hlen : 0 <= b+growth <= 1500000000) by (apply Hb; lia).
  pose proof (worm_split_range__child_safety (b+growth) u v Hlen ltac:(lia))
    as [Hcast [Hfirst Hsecond]].
  rewrite Hcast. rewrite signed_last_nbits_eq by (simpl; lia). clear -Hlen Hsecond. lia.
Qed.

Lemma proof_of_worm_battle_safety_wit_77_split_goal_2 : worm_battle_safety_wit_77_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  assert (Hcount : head0+head1+head2 < Zlength xs+Zlength ls+Zlength rs) by lia.
  pose proof (candidate_ranges__child_safety xs ls rs head0 head1 head2 a b c growth
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hcount PreH13 PreH37)
    as [Ha [Hb Hc]].
  assert (Hlen : 0 <= b+growth <= 1500000000) by (apply Hb; lia).
  pose proof (worm_split_range__child_safety (b+growth) u v Hlen ltac:(lia))
    as [Hcast [Hfirst Hsecond]].
  rewrite Hcast. rewrite signed_last_nbits_eq by (simpl; lia). clear -Hlen Hsecond. lia.
Qed.

Lemma proof_of_worm_battle_safety_wit_77 : worm_battle_safety_wit_77.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_worm_battle_safety_wit_77_split_goal_1.
  - Goal_apply proof_of_worm_battle_safety_wit_77_split_goal_2.
Qed.

Lemma proof_of_worm_battle_safety_wit_78_split_goal_1 : worm_battle_safety_wit_78_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  assert (Hcount : head0+head1+head2 < Zlength xs+Zlength ls+Zlength rs) by lia.
  pose proof (candidate_ranges__child_safety xs ls rs head0 head1 head2 a b c growth
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hcount PreH13 PreH37)
    as [Ha [Hb Hc]].
  assert (Hlen : 0 <= c+growth <= 1500000000) by (apply Hc; lia).
  pose proof (worm_split_range__child_safety (c+growth) u v Hlen ltac:(lia))
    as [Hcast [Hfirst Hsecond]].
  rewrite Hcast. rewrite signed_last_nbits_eq by (simpl; lia). clear -Hlen Hsecond. lia.
Qed.

Lemma proof_of_worm_battle_safety_wit_78_split_goal_2 : worm_battle_safety_wit_78_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  assert (Hcount : head0+head1+head2 < Zlength xs+Zlength ls+Zlength rs) by lia.
  pose proof (candidate_ranges__child_safety xs ls rs head0 head1 head2 a b c growth
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hcount PreH13 PreH37)
    as [Ha [Hb Hc]].
  assert (Hlen : 0 <= c+growth <= 1500000000) by (apply Hc; lia).
  pose proof (worm_split_range__child_safety (c+growth) u v Hlen ltac:(lia))
    as [Hcast [Hfirst Hsecond]].
  rewrite Hcast. rewrite signed_last_nbits_eq by (simpl; lia). clear -Hlen Hsecond. lia.
Qed.

Lemma proof_of_worm_battle_safety_wit_78 : worm_battle_safety_wit_78.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_worm_battle_safety_wit_78_split_goal_1.
  - Goal_apply proof_of_worm_battle_safety_wit_78_split_goal_2.
Qed.

Lemma proof_of_worm_battle_safety_wit_79_split_goal_1 : worm_battle_safety_wit_79_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  assert (Hcount : head0+head1+head2 < Zlength xs+Zlength ls+Zlength rs) by lia.
  pose proof (candidate_ranges__child_safety xs ls rs head0 head1 head2 a b c growth
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hcount PreH13 PreH37)
    as [Ha [Hb Hc]].
  assert (Hlen : 0 <= c+growth <= 1500000000) by (apply Hc; lia).
  pose proof (worm_split_range__child_safety (c+growth) u v Hlen ltac:(lia))
    as [Hcast [Hfirst Hsecond]].
  rewrite Hcast. rewrite signed_last_nbits_eq by (simpl; lia). clear -Hlen Hsecond. lia.
Qed.

Lemma proof_of_worm_battle_safety_wit_79_split_goal_2 : worm_battle_safety_wit_79_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  assert (Hcount : head0+head1+head2 < Zlength xs+Zlength ls+Zlength rs) by lia.
  pose proof (candidate_ranges__child_safety xs ls rs head0 head1 head2 a b c growth
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hcount PreH13 PreH37)
    as [Ha [Hb Hc]].
  assert (Hlen : 0 <= c+growth <= 1500000000) by (apply Hc; lia).
  pose proof (worm_split_range__child_safety (c+growth) u v Hlen ltac:(lia))
    as [Hcast [Hfirst Hsecond]].
  rewrite Hcast. rewrite signed_last_nbits_eq by (simpl; lia). clear -Hlen Hsecond. lia.
Qed.

Lemma proof_of_worm_battle_safety_wit_79 : worm_battle_safety_wit_79.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_worm_battle_safety_wit_79_split_goal_1.
  - Goal_apply proof_of_worm_battle_safety_wit_79_split_goal_2.
Qed.

Lemma proof_of_worm_battle_safety_wit_86_split_goal_1 : worm_battle_safety_wit_86_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  assert (Hx:0<=a+growth<=1500000000).
  { eapply worm_candidate_range__left_key_safety with (step:=step).
    - exact PreH12.
    - exact PreH24.
    - exact PreH26.
    - exact PreH28.
    - lia.
    - lia.
    - lia.
    - exact PreH43.
    - exact PreH42.
    - exact PreH36.
    - left; reflexivity.
    - lia.
    - exact PreH3.
    - exact PreH4. }
  destruct (worm_split_range__left_key_safety (a+growth) u v Hx ltac:(lia))
    as [Hquot [Hlo Hhi]].
  rewrite Hquot.
  rewrite signed_last_nbits_eq by (try lia; cbn; lia).
  assert (Hg:0<=growth+q<=1400000000).
  { eapply worm_growth_next__left_key_safety with (step:=step) (m:=m); eauto; lia. }
  clear - Hx Hlo Hhi Hg. lia.
Qed.

Lemma proof_of_worm_battle_safety_wit_86_split_goal_2 : worm_battle_safety_wit_86_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  assert (Hx:0<=a+growth<=1500000000).
  { eapply worm_candidate_range__left_key_safety with (step:=step).
    - exact PreH12.
    - exact PreH24.
    - exact PreH26.
    - exact PreH28.
    - lia.
    - lia.
    - lia.
    - exact PreH43.
    - exact PreH42.
    - exact PreH36.
    - left; reflexivity.
    - lia.
    - exact PreH3.
    - exact PreH4. }
  destruct (worm_split_range__left_key_safety (a+growth) u v Hx ltac:(lia))
    as [Hquot [Hlo Hhi]].
  rewrite Hquot.
  rewrite signed_last_nbits_eq by (try lia; cbn; lia).
  assert (Hg:0<=growth+q<=1400000000).
  { eapply worm_growth_next__left_key_safety with (step:=step) (m:=m); eauto; lia. }
  clear - Hx Hlo Hhi Hg. lia.
Qed.

Lemma proof_of_worm_battle_safety_wit_86 : worm_battle_safety_wit_86.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_worm_battle_safety_wit_86_split_goal_1.
  - Goal_apply proof_of_worm_battle_safety_wit_86_split_goal_2.
Qed.

Lemma proof_of_worm_battle_safety_wit_87_split_goal_1 : worm_battle_safety_wit_87_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  assert (Hx:0<=a+growth<=1500000000).
  { eapply worm_candidate_range__left_key_safety with (step:=step).
    - exact PreH12.
    - exact PreH24.
    - exact PreH26.
    - exact PreH28.
    - lia.
    - lia.
    - lia.
    - exact PreH43.
    - exact PreH42.
    - exact PreH36.
    - left; reflexivity.
    - lia.
    - exact PreH3.
    - exact PreH4. }
  destruct (worm_split_range__left_key_safety (a+growth) u v Hx ltac:(lia))
    as [Hquot [Hlo Hhi]].
  rewrite Hquot.
  rewrite signed_last_nbits_eq by (try lia; cbn; lia).
  assert (Hg:0<=growth+q<=1400000000).
  { eapply worm_growth_next__left_key_safety with (step:=step) (m:=m); eauto; lia. }
  clear - Hx Hlo Hhi Hg. lia.
Qed.

Lemma proof_of_worm_battle_safety_wit_87_split_goal_2 : worm_battle_safety_wit_87_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  assert (Hx:0<=a+growth<=1500000000).
  { eapply worm_candidate_range__left_key_safety with (step:=step).
    - exact PreH12.
    - exact PreH24.
    - exact PreH26.
    - exact PreH28.
    - lia.
    - lia.
    - lia.
    - exact PreH43.
    - exact PreH42.
    - exact PreH36.
    - left; reflexivity.
    - lia.
    - exact PreH3.
    - exact PreH4. }
  destruct (worm_split_range__left_key_safety (a+growth) u v Hx ltac:(lia))
    as [Hquot [Hlo Hhi]].
  rewrite Hquot.
  rewrite signed_last_nbits_eq by (try lia; cbn; lia).
  assert (Hg:0<=growth+q<=1400000000).
  { eapply worm_growth_next__left_key_safety with (step:=step) (m:=m); eauto; lia. }
  clear - Hx Hlo Hhi Hg. lia.
Qed.

Lemma proof_of_worm_battle_safety_wit_87 : worm_battle_safety_wit_87.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_worm_battle_safety_wit_87_split_goal_1.
  - Goal_apply proof_of_worm_battle_safety_wit_87_split_goal_2.
Qed.

Lemma proof_of_worm_battle_safety_wit_88_split_goal_1 : worm_battle_safety_wit_88_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  assert (Hx:0<=b+growth<=1500000000).
  { eapply worm_candidate_range__left_key_safety with (step:=step).
    - exact PreH13.
    - exact PreH25.
    - exact PreH27.
    - exact PreH29.
    - lia.
    - lia.
    - lia.
    - exact PreH44.
    - exact PreH43.
    - exact PreH37.
    - right; left; reflexivity.
    - exact PreH4.
    - lia.
    - exact PreH5. }
  destruct (worm_split_range__left_key_safety (b+growth) u v Hx ltac:(lia))
    as [Hquot [Hlo Hhi]].
  rewrite Hquot.
  rewrite signed_last_nbits_eq by (try lia; cbn; lia).
  assert (Hg:0<=growth+q<=1400000000).
  { eapply worm_growth_next__left_key_safety with (step:=step) (m:=m); eauto; lia. }
  clear - Hx Hlo Hhi Hg. lia.
Qed.

Lemma proof_of_worm_battle_safety_wit_88_split_goal_2 : worm_battle_safety_wit_88_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  assert (Hx:0<=b+growth<=1500000000).
  { eapply worm_candidate_range__left_key_safety with (step:=step).
    - exact PreH13.
    - exact PreH25.
    - exact PreH27.
    - exact PreH29.
    - lia.
    - lia.
    - lia.
    - exact PreH44.
    - exact PreH43.
    - exact PreH37.
    - right; left; reflexivity.
    - exact PreH4.
    - lia.
    - exact PreH5. }
  destruct (worm_split_range__left_key_safety (b+growth) u v Hx ltac:(lia))
    as [Hquot [Hlo Hhi]].
  rewrite Hquot.
  rewrite signed_last_nbits_eq by (try lia; cbn; lia).
  assert (Hg:0<=growth+q<=1400000000).
  { eapply worm_growth_next__left_key_safety with (step:=step) (m:=m); eauto; lia. }
  clear - Hx Hlo Hhi Hg. lia.
Qed.

Lemma proof_of_worm_battle_safety_wit_88 : worm_battle_safety_wit_88.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_worm_battle_safety_wit_88_split_goal_1.
  - Goal_apply proof_of_worm_battle_safety_wit_88_split_goal_2.
Qed.

Lemma proof_of_worm_battle_safety_wit_89_split_goal_1 : worm_battle_safety_wit_89_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  assert (Hx:0<=b+growth<=1500000000).
  { eapply worm_candidate_range__left_key_safety with (step:=step).
    - exact PreH13.
    - exact PreH25.
    - exact PreH27.
    - exact PreH29.
    - lia.
    - lia.
    - lia.
    - exact PreH44.
    - exact PreH43.
    - exact PreH37.
    - right; left; reflexivity.
    - exact PreH4.
    - lia.
    - exact PreH5. }
  destruct (worm_split_range__left_key_safety (b+growth) u v Hx ltac:(lia))
    as [Hquot [Hlo Hhi]].
  rewrite Hquot.
  rewrite signed_last_nbits_eq by (try lia; cbn; lia).
  assert (Hg:0<=growth+q<=1400000000).
  { eapply worm_growth_next__left_key_safety with (step:=step) (m:=m); eauto; lia. }
  clear - Hx Hlo Hhi Hg. lia.
Qed.

Lemma proof_of_worm_battle_safety_wit_89_split_goal_2 : worm_battle_safety_wit_89_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  assert (Hx:0<=b+growth<=1500000000).
  { eapply worm_candidate_range__left_key_safety with (step:=step).
    - exact PreH13.
    - exact PreH25.
    - exact PreH27.
    - exact PreH29.
    - lia.
    - lia.
    - lia.
    - exact PreH44.
    - exact PreH43.
    - exact PreH37.
    - right; left; reflexivity.
    - exact PreH4.
    - lia.
    - exact PreH5. }
  destruct (worm_split_range__left_key_safety (b+growth) u v Hx ltac:(lia))
    as [Hquot [Hlo Hhi]].
  rewrite Hquot.
  rewrite signed_last_nbits_eq by (try lia; cbn; lia).
  assert (Hg:0<=growth+q<=1400000000).
  { eapply worm_growth_next__left_key_safety with (step:=step) (m:=m); eauto; lia. }
  clear - Hx Hlo Hhi Hg. lia.
Qed.

Lemma proof_of_worm_battle_safety_wit_89 : worm_battle_safety_wit_89.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_worm_battle_safety_wit_89_split_goal_1.
  - Goal_apply proof_of_worm_battle_safety_wit_89_split_goal_2.
Qed.

Lemma proof_of_worm_battle_safety_wit_90_split_goal_1 : worm_battle_safety_wit_90_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  assert (Hx:0<=c+growth<=1500000000).
  { eapply worm_candidate_range__left_key_safety with (step:=step).
    - exact PreH13.
    - exact PreH25.
    - exact PreH27.
    - exact PreH29.
    - lia.
    - lia.
    - lia.
    - exact PreH44.
    - exact PreH43.
    - exact PreH37.
    - right; right; reflexivity.
    - exact PreH4.
    - exact PreH5.
    - lia. }
  destruct (worm_split_range__left_key_safety (c+growth) u v Hx ltac:(lia))
    as [Hquot [Hlo Hhi]].
  rewrite Hquot.
  rewrite signed_last_nbits_eq by (try lia; cbn; lia).
  assert (Hg:0<=growth+q<=1400000000).
  { eapply worm_growth_next__left_key_safety with (step:=step) (m:=m); eauto; lia. }
  clear - Hx Hlo Hhi Hg. lia.
Qed.

Lemma proof_of_worm_battle_safety_wit_90_split_goal_2 : worm_battle_safety_wit_90_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  assert (Hx:0<=c+growth<=1500000000).
  { eapply worm_candidate_range__left_key_safety with (step:=step).
    - exact PreH13.
    - exact PreH25.
    - exact PreH27.
    - exact PreH29.
    - lia.
    - lia.
    - lia.
    - exact PreH44.
    - exact PreH43.
    - exact PreH37.
    - right; right; reflexivity.
    - exact PreH4.
    - exact PreH5.
    - lia. }
  destruct (worm_split_range__left_key_safety (c+growth) u v Hx ltac:(lia))
    as [Hquot [Hlo Hhi]].
  rewrite Hquot.
  rewrite signed_last_nbits_eq by (try lia; cbn; lia).
  assert (Hg:0<=growth+q<=1400000000).
  { eapply worm_growth_next__left_key_safety with (step:=step) (m:=m); eauto; lia. }
  clear - Hx Hlo Hhi Hg. lia.
Qed.

Lemma proof_of_worm_battle_safety_wit_90 : worm_battle_safety_wit_90.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_worm_battle_safety_wit_90_split_goal_1.
  - Goal_apply proof_of_worm_battle_safety_wit_90_split_goal_2.
Qed.

Lemma proof_of_worm_battle_safety_wit_91_split_goal_1 : worm_battle_safety_wit_91_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  assert (Hx:0<=c+growth<=1500000000).
  { eapply worm_candidate_range__left_key_safety with (step:=step).
    - exact PreH13.
    - exact PreH25.
    - exact PreH27.
    - exact PreH29.
    - lia.
    - lia.
    - lia.
    - exact PreH44.
    - exact PreH43.
    - exact PreH37.
    - right; right; reflexivity.
    - exact PreH4.
    - exact PreH5.
    - lia. }
  destruct (worm_split_range__left_key_safety (c+growth) u v Hx ltac:(lia))
    as [Hquot [Hlo Hhi]].
  rewrite Hquot.
  rewrite signed_last_nbits_eq by (try lia; cbn; lia).
  assert (Hg:0<=growth+q<=1400000000).
  { eapply worm_growth_next__left_key_safety with (step:=step) (m:=m); eauto; lia. }
  clear - Hx Hlo Hhi Hg. lia.
Qed.

Lemma proof_of_worm_battle_safety_wit_91_split_goal_2 : worm_battle_safety_wit_91_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  assert (Hx:0<=c+growth<=1500000000).
  { eapply worm_candidate_range__left_key_safety with (step:=step).
    - exact PreH13.
    - exact PreH25.
    - exact PreH27.
    - exact PreH29.
    - lia.
    - lia.
    - lia.
    - exact PreH44.
    - exact PreH43.
    - exact PreH37.
    - right; right; reflexivity.
    - exact PreH4.
    - exact PreH5.
    - lia. }
  destruct (worm_split_range__left_key_safety (c+growth) u v Hx ltac:(lia))
    as [Hquot [Hlo Hhi]].
  rewrite Hquot.
  rewrite signed_last_nbits_eq by (try lia; cbn; lia).
  assert (Hg:0<=growth+q<=1400000000).
  { eapply worm_growth_next__left_key_safety with (step:=step) (m:=m); eauto; lia. }
  clear - Hx Hlo Hhi Hg. lia.
Qed.

Lemma proof_of_worm_battle_safety_wit_91 : worm_battle_safety_wit_91.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_worm_battle_safety_wit_91_split_goal_1.
  - Goal_apply proof_of_worm_battle_safety_wit_91_split_goal_2.
Qed.

Lemma proof_of_worm_battle_safety_wit_92_split_goal_1 : worm_battle_safety_wit_92_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hlength : 0<=a+growth<=1500000000).
  { eapply (worm_selected_range__right_key_safety xs ls rs head0 head1 head2 a b c a growth).
    - lia.
    - lia.
    - lia.
    - lia.
    - intros t Ht. pose proof (PreH22 t ltac:(lia)). lia.
    - intros t Ht. pose proof (PreH35 t ltac:(lia)). lia.
    - intros t Ht. pose proof (PreH35 t ltac:(lia)). lia.
    - exact PreH12.
    - lia.
    - lia.
    - lia.
    - auto.
    - exact PreH36. }
  pose proof (worm_split_range__right_key_safety (a+growth) u v Hlength ltac:(lia)) as Hparts.
  assert (Hproduct : 0<=(a+growth)*u) by (apply Z.mul_nonneg_nonneg; lia).
  rewrite (zdiv_equiv ((a+growth)*u) v ltac:(lia) ltac:(lia)).
  rewrite (signed_last_nbits_eq ((a+growth)*u/v) 32 ltac:(lia) ltac:(change (-2147483648<=(a+growth)*u/v<2147483648); lia)).
  lia.
Qed.

Lemma proof_of_worm_battle_safety_wit_92_split_goal_2 : worm_battle_safety_wit_92_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hlength : 0<=a+growth<=1500000000).
  { eapply (worm_selected_range__right_key_safety xs ls rs head0 head1 head2 a b c a growth).
    - lia.
    - lia.
    - lia.
    - lia.
    - intros t Ht. pose proof (PreH22 t ltac:(lia)). lia.
    - intros t Ht. pose proof (PreH35 t ltac:(lia)). lia.
    - intros t Ht. pose proof (PreH35 t ltac:(lia)). lia.
    - exact PreH12.
    - lia.
    - lia.
    - lia.
    - auto.
    - exact PreH36. }
  pose proof (worm_split_range__right_key_safety (a+growth) u v Hlength ltac:(lia)) as Hparts.
  assert (Hproduct : 0<=(a+growth)*u) by (apply Z.mul_nonneg_nonneg; lia).
  rewrite (zdiv_equiv ((a+growth)*u) v ltac:(lia) ltac:(lia)).
  rewrite (signed_last_nbits_eq ((a+growth)*u/v) 32 ltac:(lia) ltac:(change (-2147483648<=(a+growth)*u/v<2147483648); lia)).
  lia.
Qed.

Lemma proof_of_worm_battle_safety_wit_92 : worm_battle_safety_wit_92.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_worm_battle_safety_wit_92_split_goal_1.
  - Goal_apply proof_of_worm_battle_safety_wit_92_split_goal_2.
Qed.

Lemma proof_of_worm_battle_safety_wit_93_split_goal_1 : worm_battle_safety_wit_93_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hlength : 0<=a+growth<=1500000000).
  { eapply (worm_selected_range__right_key_safety xs ls rs head0 head1 head2 a b c a growth).
    - lia.
    - lia.
    - lia.
    - lia.
    - intros t Ht. pose proof (PreH22 t ltac:(lia)). lia.
    - intros t Ht. pose proof (PreH35 t ltac:(lia)). lia.
    - intros t Ht. pose proof (PreH35 t ltac:(lia)). lia.
    - exact PreH12.
    - lia.
    - lia.
    - lia.
    - auto.
    - exact PreH36. }
  pose proof (worm_split_range__right_key_safety (a+growth) u v Hlength ltac:(lia)) as Hparts.
  assert (Hproduct : 0<=(a+growth)*u) by (apply Z.mul_nonneg_nonneg; lia).
  rewrite (zdiv_equiv ((a+growth)*u) v ltac:(lia) ltac:(lia)).
  rewrite (signed_last_nbits_eq ((a+growth)*u/v) 32 ltac:(lia) ltac:(change (-2147483648<=(a+growth)*u/v<2147483648); lia)).
  lia.
Qed.

Lemma proof_of_worm_battle_safety_wit_93_split_goal_2 : worm_battle_safety_wit_93_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hlength : 0<=a+growth<=1500000000).
  { eapply (worm_selected_range__right_key_safety xs ls rs head0 head1 head2 a b c a growth).
    - lia.
    - lia.
    - lia.
    - lia.
    - intros t Ht. pose proof (PreH22 t ltac:(lia)). lia.
    - intros t Ht. pose proof (PreH35 t ltac:(lia)). lia.
    - intros t Ht. pose proof (PreH35 t ltac:(lia)). lia.
    - exact PreH12.
    - lia.
    - lia.
    - lia.
    - auto.
    - exact PreH36. }
  pose proof (worm_split_range__right_key_safety (a+growth) u v Hlength ltac:(lia)) as Hparts.
  assert (Hproduct : 0<=(a+growth)*u) by (apply Z.mul_nonneg_nonneg; lia).
  rewrite (zdiv_equiv ((a+growth)*u) v ltac:(lia) ltac:(lia)).
  rewrite (signed_last_nbits_eq ((a+growth)*u/v) 32 ltac:(lia) ltac:(change (-2147483648<=(a+growth)*u/v<2147483648); lia)).
  lia.
Qed.

Lemma proof_of_worm_battle_safety_wit_93 : worm_battle_safety_wit_93.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_worm_battle_safety_wit_93_split_goal_1.
  - Goal_apply proof_of_worm_battle_safety_wit_93_split_goal_2.
Qed.

Lemma proof_of_worm_battle_safety_wit_94_split_goal_1 : worm_battle_safety_wit_94_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hlength : 0<=b+growth<=1500000000).
  { eapply (worm_selected_range__right_key_safety xs ls rs head0 head1 head2 a b c b growth).
    - lia.
    - lia.
    - lia.
    - lia.
    - intros t Ht. pose proof (PreH23 t ltac:(lia)). lia.
    - intros t Ht. pose proof (PreH36 t ltac:(lia)). lia.
    - intros t Ht. pose proof (PreH36 t ltac:(lia)). lia.
    - exact PreH13.
    - lia.
    - lia.
    - lia.
    - auto.
    - exact PreH37. }
  pose proof (worm_split_range__right_key_safety (b+growth) u v Hlength ltac:(lia)) as Hparts.
  assert (Hproduct : 0<=(b+growth)*u) by (apply Z.mul_nonneg_nonneg; lia).
  rewrite (zdiv_equiv ((b+growth)*u) v ltac:(lia) ltac:(lia)).
  rewrite (signed_last_nbits_eq ((b+growth)*u/v) 32 ltac:(lia) ltac:(change (-2147483648<=(b+growth)*u/v<2147483648); lia)).
  lia.
Qed.

Lemma proof_of_worm_battle_safety_wit_94_split_goal_2 : worm_battle_safety_wit_94_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hlength : 0<=b+growth<=1500000000).
  { eapply (worm_selected_range__right_key_safety xs ls rs head0 head1 head2 a b c b growth).
    - lia.
    - lia.
    - lia.
    - lia.
    - intros t Ht. pose proof (PreH23 t ltac:(lia)). lia.
    - intros t Ht. pose proof (PreH36 t ltac:(lia)). lia.
    - intros t Ht. pose proof (PreH36 t ltac:(lia)). lia.
    - exact PreH13.
    - lia.
    - lia.
    - lia.
    - auto.
    - exact PreH37. }
  pose proof (worm_split_range__right_key_safety (b+growth) u v Hlength ltac:(lia)) as Hparts.
  assert (Hproduct : 0<=(b+growth)*u) by (apply Z.mul_nonneg_nonneg; lia).
  rewrite (zdiv_equiv ((b+growth)*u) v ltac:(lia) ltac:(lia)).
  rewrite (signed_last_nbits_eq ((b+growth)*u/v) 32 ltac:(lia) ltac:(change (-2147483648<=(b+growth)*u/v<2147483648); lia)).
  lia.
Qed.

Lemma proof_of_worm_battle_safety_wit_94 : worm_battle_safety_wit_94.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_worm_battle_safety_wit_94_split_goal_1.
  - Goal_apply proof_of_worm_battle_safety_wit_94_split_goal_2.
Qed.

Lemma proof_of_worm_battle_safety_wit_95_split_goal_1 : worm_battle_safety_wit_95_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hlength : 0<=b+growth<=1500000000).
  { eapply (worm_selected_range__right_key_safety xs ls rs head0 head1 head2 a b c b growth).
    - lia.
    - lia.
    - lia.
    - lia.
    - intros t Ht. pose proof (PreH23 t ltac:(lia)). lia.
    - intros t Ht. pose proof (PreH36 t ltac:(lia)). lia.
    - intros t Ht. pose proof (PreH36 t ltac:(lia)). lia.
    - exact PreH13.
    - lia.
    - lia.
    - lia.
    - auto.
    - exact PreH37. }
  pose proof (worm_split_range__right_key_safety (b+growth) u v Hlength ltac:(lia)) as Hparts.
  assert (Hproduct : 0<=(b+growth)*u) by (apply Z.mul_nonneg_nonneg; lia).
  rewrite (zdiv_equiv ((b+growth)*u) v ltac:(lia) ltac:(lia)).
  rewrite (signed_last_nbits_eq ((b+growth)*u/v) 32 ltac:(lia) ltac:(change (-2147483648<=(b+growth)*u/v<2147483648); lia)).
  lia.
Qed.

Lemma proof_of_worm_battle_safety_wit_95_split_goal_2 : worm_battle_safety_wit_95_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hlength : 0<=b+growth<=1500000000).
  { eapply (worm_selected_range__right_key_safety xs ls rs head0 head1 head2 a b c b growth).
    - lia.
    - lia.
    - lia.
    - lia.
    - intros t Ht. pose proof (PreH23 t ltac:(lia)). lia.
    - intros t Ht. pose proof (PreH36 t ltac:(lia)). lia.
    - intros t Ht. pose proof (PreH36 t ltac:(lia)). lia.
    - exact PreH13.
    - lia.
    - lia.
    - lia.
    - auto.
    - exact PreH37. }
  pose proof (worm_split_range__right_key_safety (b+growth) u v Hlength ltac:(lia)) as Hparts.
  assert (Hproduct : 0<=(b+growth)*u) by (apply Z.mul_nonneg_nonneg; lia).
  rewrite (zdiv_equiv ((b+growth)*u) v ltac:(lia) ltac:(lia)).
  rewrite (signed_last_nbits_eq ((b+growth)*u/v) 32 ltac:(lia) ltac:(change (-2147483648<=(b+growth)*u/v<2147483648); lia)).
  lia.
Qed.

Lemma proof_of_worm_battle_safety_wit_95 : worm_battle_safety_wit_95.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_worm_battle_safety_wit_95_split_goal_1.
  - Goal_apply proof_of_worm_battle_safety_wit_95_split_goal_2.
Qed.

Lemma proof_of_worm_battle_safety_wit_96_split_goal_1 : worm_battle_safety_wit_96_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hlength : 0<=c+growth<=1500000000).
  { eapply (worm_selected_range__right_key_safety xs ls rs head0 head1 head2 a b c c growth).
    - lia.
    - lia.
    - lia.
    - lia.
    - intros t Ht. pose proof (PreH23 t ltac:(lia)). lia.
    - intros t Ht. pose proof (PreH36 t ltac:(lia)). lia.
    - intros t Ht. pose proof (PreH36 t ltac:(lia)). lia.
    - exact PreH13.
    - lia.
    - lia.
    - lia.
    - auto.
    - exact PreH37. }
  pose proof (worm_split_range__right_key_safety (c+growth) u v Hlength ltac:(lia)) as Hparts.
  assert (Hproduct : 0<=(c+growth)*u) by (apply Z.mul_nonneg_nonneg; lia).
  rewrite (zdiv_equiv ((c+growth)*u) v ltac:(lia) ltac:(lia)).
  rewrite (signed_last_nbits_eq ((c+growth)*u/v) 32 ltac:(lia) ltac:(change (-2147483648<=(c+growth)*u/v<2147483648); lia)).
  lia.
Qed.

Lemma proof_of_worm_battle_safety_wit_96_split_goal_2 : worm_battle_safety_wit_96_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hlength : 0<=c+growth<=1500000000).
  { eapply (worm_selected_range__right_key_safety xs ls rs head0 head1 head2 a b c c growth).
    - lia.
    - lia.
    - lia.
    - lia.
    - intros t Ht. pose proof (PreH23 t ltac:(lia)). lia.
    - intros t Ht. pose proof (PreH36 t ltac:(lia)). lia.
    - intros t Ht. pose proof (PreH36 t ltac:(lia)). lia.
    - exact PreH13.
    - lia.
    - lia.
    - lia.
    - auto.
    - exact PreH37. }
  pose proof (worm_split_range__right_key_safety (c+growth) u v Hlength ltac:(lia)) as Hparts.
  assert (Hproduct : 0<=(c+growth)*u) by (apply Z.mul_nonneg_nonneg; lia).
  rewrite (zdiv_equiv ((c+growth)*u) v ltac:(lia) ltac:(lia)).
  rewrite (signed_last_nbits_eq ((c+growth)*u/v) 32 ltac:(lia) ltac:(change (-2147483648<=(c+growth)*u/v<2147483648); lia)).
  lia.
Qed.

Lemma proof_of_worm_battle_safety_wit_96 : worm_battle_safety_wit_96.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_worm_battle_safety_wit_96_split_goal_1.
  - Goal_apply proof_of_worm_battle_safety_wit_96_split_goal_2.
Qed.

Lemma proof_of_worm_battle_safety_wit_97_split_goal_1 : worm_battle_safety_wit_97_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hlength : 0<=c+growth<=1500000000).
  { eapply (worm_selected_range__right_key_safety xs ls rs head0 head1 head2 a b c c growth).
    - lia.
    - lia.
    - lia.
    - lia.
    - intros t Ht. pose proof (PreH23 t ltac:(lia)). lia.
    - intros t Ht. pose proof (PreH36 t ltac:(lia)). lia.
    - intros t Ht. pose proof (PreH36 t ltac:(lia)). lia.
    - exact PreH13.
    - lia.
    - lia.
    - lia.
    - auto.
    - exact PreH37. }
  pose proof (worm_split_range__right_key_safety (c+growth) u v Hlength ltac:(lia)) as Hparts.
  assert (Hproduct : 0<=(c+growth)*u) by (apply Z.mul_nonneg_nonneg; lia).
  rewrite (zdiv_equiv ((c+growth)*u) v ltac:(lia) ltac:(lia)).
  rewrite (signed_last_nbits_eq ((c+growth)*u/v) 32 ltac:(lia) ltac:(change (-2147483648<=(c+growth)*u/v<2147483648); lia)).
  lia.
Qed.

Lemma proof_of_worm_battle_safety_wit_97_split_goal_2 : worm_battle_safety_wit_97_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hlength : 0<=c+growth<=1500000000).
  { eapply (worm_selected_range__right_key_safety xs ls rs head0 head1 head2 a b c c growth).
    - lia.
    - lia.
    - lia.
    - lia.
    - intros t Ht. pose proof (PreH23 t ltac:(lia)). lia.
    - intros t Ht. pose proof (PreH36 t ltac:(lia)). lia.
    - intros t Ht. pose proof (PreH36 t ltac:(lia)). lia.
    - exact PreH13.
    - lia.
    - lia.
    - lia.
    - auto.
    - exact PreH37. }
  pose proof (worm_split_range__right_key_safety (c+growth) u v Hlength ltac:(lia)) as Hparts.
  assert (Hproduct : 0<=(c+growth)*u) by (apply Z.mul_nonneg_nonneg; lia).
  rewrite (zdiv_equiv ((c+growth)*u) v ltac:(lia) ltac:(lia)).
  rewrite (signed_last_nbits_eq ((c+growth)*u/v) 32 ltac:(lia) ltac:(change (-2147483648<=(c+growth)*u/v<2147483648); lia)).
  lia.
Qed.

Lemma proof_of_worm_battle_safety_wit_97 : worm_battle_safety_wit_97.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_worm_battle_safety_wit_97_split_goal_1.
  - Goal_apply proof_of_worm_battle_safety_wit_97_split_goal_2.
Qed.

Lemma proof_of_worm_battle_entail_wit_1 : worm_battle_entail_wit_1.
Proof.
LLM_pre_process ltac:(lia || int_auto).
prop_apply_p (IntArray.full_Zlength initial n xs).
Intros_p Hlen.
Left.
Exists (@nil Z) (@nil Z) (@nil Z) 0 0 0 0 0 0.
split_pure_spatial.
- sep_apply_l_atomic (IntArray.undef_full_to_undef_seg left m).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg right m).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg cut m).
  sep_apply_r_atomic (proj2 (IntArray.seg_empty left 0 0)).
  split_pure_spatial; [| dump_pre_spatial; reflexivity].
  sep_apply_r_atomic (proj2 (IntArray.seg_empty right 0 0)).
  split_pure_spatial; [| dump_pre_spatial; reflexivity].
  sep_apply_r_atomic (proj2 (IntArray.seg_empty cut 0 0)).
  split_pure_spatial; [| dump_pre_spatial; reflexivity].
  cancel.
- split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia;
  try (simpl; exact I).
  all: try (intros t Ht; lia).
  all: try (rewrite worm_remaining_zero__battle_initialization;
    eapply worm_initial_bounds__battle_initialization; eauto).
  all: try (unfold WormBirthKeys; intros t Ht; rewrite Zlength_nil in Ht; lia).
  all: try (rewrite worm_remaining_zero__battle_initialization;
    apply worm_run_zero__battle_initialization).
  all: try (rewrite Zlength_nil; reflexivity).
Qed.

Lemma proof_of_worm_battle_entail_wit_2_1 : worm_battle_entail_wit_2_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH14 head0 ltac:(lia)) as Ha.
  pose proof (PreH27 head1 ltac:(lia)) as Hb.
  pose proof (PreH27 head2 ltac:(lia)) as Hc.
  assert (Hcand : WormCandidates xs ls rs head0 head1 head2 (Znth head0 xs 0) (Znth head1 ls 0) (Znth head2 rs 0)).
  { unfold WormCandidates. repeat split;
      first [left; split; [lia | reflexivity] | right; split; [lia | reflexivity]]. }
  Right.
  Exists ls rs cs step (Znth head0 xs 0) (Znth head1 ls 0) (Znth head2 rs 0) head2 head1 head0 tail growth.
  repeat rewrite Z.sub_0_r.
  split_pure_spatial.
  - sepcon_assoc_change. cancel.
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_worm_battle_entail_wit_2_2 : worm_battle_entail_wit_2_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH27 head1 ltac:(lia)) as Hb.
  pose proof (PreH27 head2 ltac:(lia)) as Hc.
  assert (Hcand : WormCandidates xs ls rs head0 head1 head2 (-2000000000) (Znth head1 ls 0) (Znth head2 rs 0)).
  { unfold WormCandidates. repeat split;
      first [left; split; [lia | reflexivity] | right; split; [lia | reflexivity]]. }
  Right.
  Exists ls rs cs step (-2000000000) (Znth head1 ls 0) (Znth head2 rs 0) head2 head1 head0 tail growth.
  repeat rewrite Z.sub_0_r.
  split_pure_spatial.
  - sepcon_assoc_change. cancel.
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_worm_battle_entail_wit_2_3 : worm_battle_entail_wit_2_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH14 head0 ltac:(lia)) as Ha.
  pose proof (PreH27 head2 ltac:(lia)) as Hc.
  assert (Hcand : WormCandidates xs ls rs head0 head1 head2 (Znth head0 xs 0) (-2000000000) (Znth head2 rs 0)).
  { unfold WormCandidates. repeat split;
      first [left; split; [lia | reflexivity] | right; split; [lia | reflexivity]]. }
  Right.
  Exists ls rs cs step (Znth head0 xs 0) (-2000000000) (Znth head2 rs 0) head2 head1 head0 tail growth.
  repeat rewrite Z.sub_0_r.
  split_pure_spatial.
  - sepcon_assoc_change. cancel.
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_worm_battle_entail_wit_2_4 : worm_battle_entail_wit_2_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH14 head0 ltac:(lia)) as Ha.
  pose proof (PreH27 head1 ltac:(lia)) as Hb.
  assert (Hcand : WormCandidates xs ls rs head0 head1 head2 (Znth head0 xs 0) (Znth head1 ls 0) (-2000000000)).
  { unfold WormCandidates. repeat split;
      first [left; split; [lia | reflexivity] | right; split; [lia | reflexivity]]. }
  Right.
  Exists ls rs cs step (Znth head0 xs 0) (Znth head1 ls 0) (-2000000000) head2 head1 head0 tail growth.
  repeat rewrite Z.sub_0_r.
  split_pure_spatial.
  - sepcon_assoc_change. cancel.
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_worm_battle_entail_wit_2_5 : worm_battle_entail_wit_2_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH14 head0 ltac:(lia)) as Ha.
  assert (Hcand : WormCandidates xs ls rs head0 head1 head2 (Znth head0 xs 0) (-2000000000) (-2000000000)).
  { unfold WormCandidates. repeat split;
      first [left; split; [lia | reflexivity] | right; split; [lia | reflexivity]]. }
  Left.
  Exists ls rs cs step (Znth head0 xs 0) (-2000000000) (-2000000000) head2 head1 head0 tail growth.
  repeat rewrite Z.sub_0_r.
  split_pure_spatial.
  - sepcon_assoc_change. cancel.
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_worm_battle_entail_wit_2_6 : worm_battle_entail_wit_2_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH14 head0 ltac:(lia)) as Ha.
  assert (Hcand : WormCandidates xs ls rs head0 head1 head2 (Znth head0 xs 0) (-2000000000) (-2000000000)).
  { unfold WormCandidates. repeat split;
      first [left; split; [lia | reflexivity] | right; split; [lia | reflexivity]]. }
  Right.
  Exists ls rs cs step (Znth head0 xs 0) (-2000000000) (-2000000000) head2 head1 head0 tail growth.
  repeat rewrite Z.sub_0_r.
  split_pure_spatial.
  - sepcon_assoc_change. cancel.
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_worm_battle_entail_wit_3_1 : worm_battle_entail_wit_3_1.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (worm_selected_max__cut_transition xs ls rs head0 head1 head2 a b c
    PreH23 PreH33 PreH34 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(intros t Ht; pose proof (PreH22 t ltac:(lia)); lia)
    ltac:(intros t Ht; pose proof (PreH35 t ltac:(lia)); lia)
    ltac:(intros t Ht; pose proof (PreH35 t ltac:(lia)); lia)
    PreH12 PreH3 PreH4) as [Hlive [Hkey Hmax]].
  destruct (worm_pop_three__cut_transition xs ls rs head0 head1 head2
    (head0+1) head1 head2 a ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(left; repeat split; auto)) as [Hpop [J0 [J1 J2]]].
  assert (Hgnew: growth+q<=1400000000).
  { assert (Hstep:step+1<=7000000) by lia.
    assert (Hmul:(step+1)*q<=7000000*200).
    { apply Z.mul_le_mono_nonneg; lia. }
    rewrite PreH40. lia. }
  destruct (worm_advance__cut_transition xs ls rs cs step growth q u v
    head0 head1 head2 (head0+1) head1 head2 a
    PreH44 ltac:(lia) ltac:(lia) PreH40 PreH37 PreH17 ltac:(lia) PreH41 Hgnew
    ltac:(lia) ltac:(lia) ltac:(lia) J0 ltac:(lia) ltac:(lia)
    ltac:(intros t Ht; pose proof (PreH22 t ltac:(lia)); lia)
    ltac:(intros t Ht; pose proof (PreH35 t ltac:(lia)); lia)
    PreH36 Hmax Hpop ltac:(left; exact PreH48) PreH33 PreH34 PreH45 PreH46 PreH47)
    as [Hdl [Hdr [Bkey [Brem [Hbirth [Hrun [Bcuts [Bprev [Bx Bk]]]]]]]]].
  assert (Hcast:signed_last_nbits (((a+growth)*u) ÷ v) 32=(a+growth)*u/v).
  { rewrite Z.quot_div_nonneg by nia.
    apply signed_last_nbits_eq; [lia|].
    destruct (worm_split_bounds__cut_transition (a+growth) u v ltac:(lia) ltac:(lia)).
    change (-2147483648 <= (a+growth)*u/v < 2147483648). lia. }
  rewrite Hcast.
  Right.
  Exists (ls++(cons ((a+growth)*u/v-(growth+q)) nil)) (rs++(cons (a+growth-(a+growth)*u/v-(growth+q)) nil)) (cs++(cons (a+growth) nil)) (head0+1) head1 (tail+1) head2 (growth+q) (step+1).
  split_pure_spatial.
  - sepcon_assoc_change. cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia;
      try (rewrite Zlength_app_cons; lia);
      try (replace (step+1-1) with step by lia; exact Bprev);
      try (intros t Ht; specialize (Bkey t ltac:(lia)); lia);
      try (replace ((step+1)*q) with (step*q+q) by ring; lia).
Qed.

Lemma proof_of_worm_battle_entail_wit_3_2 : worm_battle_entail_wit_3_2.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (worm_selected_max__cut_transition xs ls rs head0 head1 head2 a b c
    PreH23 PreH33 PreH34 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(intros t Ht; pose proof (PreH22 t ltac:(lia)); lia)
    ltac:(intros t Ht; pose proof (PreH35 t ltac:(lia)); lia)
    ltac:(intros t Ht; pose proof (PreH35 t ltac:(lia)); lia)
    PreH12 PreH3 PreH4) as [Hlive [Hkey Hmax]].
  destruct (worm_pop_three__cut_transition xs ls rs head0 head1 head2
    (head0+1) head1 head2 a ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(left; repeat split; auto)) as [Hpop [J0 [J1 J2]]].
  assert (Hgnew: growth+q<=1400000000).
  { assert (Hstep:step+1<=7000000) by lia.
    assert (Hmul:(step+1)*q<=7000000*200).
    { apply Z.mul_le_mono_nonneg; lia. }
    rewrite PreH40. lia. }
  destruct (worm_advance__cut_transition xs ls rs cs step growth q u v
    head0 head1 head2 (head0+1) head1 head2 a
    PreH44 ltac:(lia) ltac:(lia) PreH40 PreH37 PreH17 ltac:(lia) PreH41 Hgnew
    ltac:(lia) ltac:(lia) ltac:(lia) J0 ltac:(lia) ltac:(lia)
    ltac:(intros t Ht; pose proof (PreH22 t ltac:(lia)); lia)
    ltac:(intros t Ht; pose proof (PreH35 t ltac:(lia)); lia)
    PreH36 Hmax Hpop ltac:(right; exact PreH48) PreH33 PreH34 PreH45 PreH46 PreH47)
    as [Hdl [Hdr [Bkey [Brem [Hbirth [Hrun [Bcuts [Bprev [Bx Bk]]]]]]]]].
  assert (Hcast:signed_last_nbits (((a+growth)*u) ÷ v) 32=(a+growth)*u/v).
  { rewrite Z.quot_div_nonneg by nia.
    apply signed_last_nbits_eq; [lia|].
    destruct (worm_split_bounds__cut_transition (a+growth) u v ltac:(lia) ltac:(lia)).
    change (-2147483648 <= (a+growth)*u/v < 2147483648). lia. }
  rewrite Hcast.
  Right.
  Exists (ls++(cons ((a+growth)*u/v-(growth+q)) nil)) (rs++(cons (a+growth-(a+growth)*u/v-(growth+q)) nil)) (cs++(cons (a+growth) nil)) (head0+1) head1 (tail+1) head2 (growth+q) (step+1).
  split_pure_spatial.
  - sepcon_assoc_change. cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia;
      try (rewrite Zlength_app_cons; lia);
      try (replace (step+1-1) with step by lia; exact Bprev);
      try (intros t Ht; specialize (Bkey t ltac:(lia)); lia);
      try (replace ((step+1)*q) with (step*q+q) by ring; lia).
Qed.

Lemma proof_of_worm_battle_entail_wit_3_3 : worm_battle_entail_wit_3_3.
Proof.
  LLM_pre_process ltac:(lia).
  assert (head0=0 /\ head1=0 /\ head2=0) as Hheads by lia.
  destruct Hheads as [H0 [H1 H2]].
  unfold WormCandidates in PreH13.
  destruct PreH13 as [Ha [Hb Hc]].
  assert (a=Znth 0 xs 0) as Ha0.
  { destruct Ha as [[? ?]|[? ?]]; subst; try lia; assumption. }
  pose proof (PreH23 0 ltac:(lia)) as Hbound.
  destruct Hb as [[? ?]|[? ?]]; destruct Hc as [[? ?]|[? ?]];
    rewrite ?H0, ?H1, ?H2 in *; lia.
Qed.

Lemma proof_of_worm_battle_entail_wit_3_4 : worm_battle_entail_wit_3_4.
Proof.
  LLM_pre_process ltac:(lia).
  assert (HC:WormCandidates ls xs rs head1 head0 head2 b a c).
  { unfold WormCandidates in *. tauto. }
  destruct (worm_selected_max__cut_transition ls xs rs head1 head0 head2 b a c
    PreH34 PreH24 PreH35 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(intros t Ht; pose proof (PreH36 t ltac:(lia)); lia)
    ltac:(intros t Ht; pose proof (PreH23 t ltac:(lia)); lia)
    ltac:(intros t Ht; pose proof (PreH36 t ltac:(lia)); lia)
    HC PreH4 PreH5) as [Hlive [Hkey Hrot]].
  pose proof (Permutation_Forall (Permutation_app_swap_app
    (sublist head1 (Zlength ls) ls) (sublist head0 (Zlength xs) xs)
    (sublist head2 (Zlength rs) rs)) Hrot) as Hmax.
  destruct (worm_pop_three__cut_transition xs ls rs head0 head1 head2
    head0 (head1+1) head2 b ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(right; left; repeat split; auto)) as [Hpop [J0 [J1 J2]]].
  assert (Hgnew: growth+q<=1400000000).
  { assert (Hstep:step+1<=7000000) by lia.
    assert (Hmul:(step+1)*q<=7000000*200).
    { apply Z.mul_le_mono_nonneg; lia. }
    rewrite PreH41. lia. }
  destruct (worm_advance__cut_transition xs ls rs cs step growth q u v
    head0 head1 head2 head0 (head1+1) head2 b
    PreH45 ltac:(lia) ltac:(lia) PreH41 PreH38 PreH18 ltac:(lia) PreH42 Hgnew
    ltac:(lia) ltac:(lia) ltac:(lia) J0 ltac:(lia) ltac:(lia)
    ltac:(intros t Ht; pose proof (PreH23 t ltac:(lia)); lia)
    ltac:(intros t Ht; pose proof (PreH36 t ltac:(lia)); lia)
    PreH37 Hmax Hpop ltac:(right; exact PreH49) PreH34 PreH35 PreH46 PreH47 PreH48)
    as [Hdl [Hdr [Bkey [Brem [Hbirth [Hrun [Bcuts [Bprev [Bx Bk]]]]]]]]].
  assert (Hcast:signed_last_nbits (((b+growth)*u) ÷ v) 32=(b+growth)*u/v).
  { rewrite Z.quot_div_nonneg by nia.
    apply signed_last_nbits_eq; [lia|].
    destruct (worm_split_bounds__cut_transition (b+growth) u v ltac:(lia) ltac:(lia)).
    change (-2147483648 <= (b+growth)*u/v < 2147483648). lia. }
  rewrite Hcast.
  Right.
  Exists (ls++(cons ((b+growth)*u/v-(growth+q)) nil)) (rs++(cons (b+growth-(b+growth)*u/v-(growth+q)) nil)) (cs++(cons (b+growth) nil)) head0 (head1+1) (tail+1) head2 (growth+q) (step+1).
  split_pure_spatial.
  - sepcon_assoc_change. cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia;
      try (rewrite Zlength_app_cons; lia);
      try (replace (step+1-1) with step by lia; exact Bprev);
      try (intros t Ht; specialize (Bkey t ltac:(lia)); lia);
      try (replace ((step+1)*q) with (step*q+q) by ring; lia).
Qed.

Lemma proof_of_worm_battle_entail_wit_3_5 : worm_battle_entail_wit_3_5.
Proof.
  LLM_pre_process ltac:(lia).
  assert (head0=0 /\ head1=0 /\ head2=0) as Hheads by lia.
  destruct Hheads as [H0 [H1 H2]].
  unfold WormCandidates in PreH13.
  destruct PreH13 as [Ha [Hb Hc]].
  assert (a=Znth 0 xs 0) as Ha0.
  { destruct Ha as [[? ?]|[? ?]]; subst; try lia; assumption. }
  pose proof (PreH23 0 ltac:(lia)) as Hbound.
  destruct Hb as [[? ?]|[? ?]]; destruct Hc as [[? ?]|[? ?]];
    rewrite ?H0, ?H1, ?H2 in *; lia.
Qed.

Lemma proof_of_worm_battle_entail_wit_3_6 : worm_battle_entail_wit_3_6.
Proof.
  LLM_pre_process ltac:(lia).
  assert (HC:WormCandidates rs xs ls head2 head0 head1 c a b).
  { unfold WormCandidates in *. tauto. }
  destruct (worm_selected_max__cut_transition rs xs ls head2 head0 head1 c a b
    PreH35 PreH24 PreH34 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(intros t Ht; pose proof (PreH36 t ltac:(lia)); lia)
    ltac:(intros t Ht; pose proof (PreH23 t ltac:(lia)); lia)
    ltac:(intros t Ht; pose proof (PreH36 t ltac:(lia)); lia)
    HC PreH4 PreH5) as [Hlive [Hkey Hrot]].
  pose proof (Permutation_Forall (Permutation_app_rot
    (sublist head2 (Zlength rs) rs) (sublist head0 (Zlength xs) xs)
    (sublist head1 (Zlength ls) ls)) Hrot) as Hmax.
  destruct (worm_pop_three__cut_transition xs ls rs head0 head1 head2
    head0 head1 (head2+1) c ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(right; right; repeat split; auto)) as [Hpop [J0 [J1 J2]]].
  assert (Hgnew: growth+q<=1400000000).
  { assert (Hstep:step+1<=7000000) by lia.
    assert (Hmul:(step+1)*q<=7000000*200).
    { apply Z.mul_le_mono_nonneg; lia. }
    rewrite PreH41. lia. }
  destruct (worm_advance__cut_transition xs ls rs cs step growth q u v
    head0 head1 head2 head0 head1 (head2+1) c
    PreH45 ltac:(lia) ltac:(lia) PreH41 PreH38 PreH18 ltac:(lia) PreH42 Hgnew
    ltac:(lia) ltac:(lia) ltac:(lia) J0 ltac:(lia) ltac:(lia)
    ltac:(intros t Ht; pose proof (PreH23 t ltac:(lia)); lia)
    ltac:(intros t Ht; pose proof (PreH36 t ltac:(lia)); lia)
    PreH37 Hmax Hpop ltac:(right; exact PreH49) PreH34 PreH35 PreH46 PreH47 PreH48)
    as [Hdl [Hdr [Bkey [Brem [Hbirth [Hrun [Bcuts [Bprev [Bx Bk]]]]]]]]].
  assert (Hcast:signed_last_nbits (((c+growth)*u) ÷ v) 32=(c+growth)*u/v).
  { rewrite Z.quot_div_nonneg by nia.
    apply signed_last_nbits_eq; [lia|].
    destruct (worm_split_bounds__cut_transition (c+growth) u v ltac:(lia) ltac:(lia)).
    change (-2147483648 <= (c+growth)*u/v < 2147483648). lia. }
  rewrite Hcast.
  Right.
  Exists (ls++(cons ((c+growth)*u/v-(growth+q)) nil)) (rs++(cons (c+growth-(c+growth)*u/v-(growth+q)) nil)) (cs++(cons (c+growth) nil)) head0 head1 (tail+1) (head2+1) (growth+q) (step+1).
  split_pure_spatial.
  - sepcon_assoc_change. cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia;
      try (rewrite Zlength_app_cons; lia);
      try (replace (step+1-1) with step by lia; exact Bprev);
      try (intros t Ht; specialize (Bkey t ltac:(lia)); lia);
      try (replace ((step+1)*q) with (step*q+q) by ring; lia).
Qed.

Lemma proof_of_worm_battle_entail_wit_4_1_split_goal_1 : worm_battle_entail_wit_4_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: intros; simpl in *; tauto.
Qed.

Lemma proof_of_worm_battle_entail_wit_4_1_split_goal_2 : worm_battle_entail_wit_4_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: simpl.
  all: replace (m * q) with growth by nia.
  all: exact PreH38.
Qed.

Lemma proof_of_worm_battle_entail_wit_4_1_split_goal_3 : worm_battle_entail_wit_4_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: exact I.
Qed.

Lemma proof_of_worm_battle_entail_wit_4_1_split_goal_4 : worm_battle_entail_wit_4_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: reflexivity.
Qed.

Lemma proof_of_worm_battle_entail_wit_4_1_split_goal_5 : worm_battle_entail_wit_4_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: intros; apply PreH28; replace growth with (m * q) by nia; assumption.
Qed.

Lemma proof_of_worm_battle_entail_wit_4_1_split_goal_6 : worm_battle_entail_wit_4_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: intros; apply PreH27; lia.
Qed.

Lemma proof_of_worm_battle_entail_wit_4_1 : worm_battle_entail_wit_4_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_worm_battle_entail_wit_4_1_split_goal_1.
  - Goal_apply proof_of_worm_battle_entail_wit_4_1_split_goal_2.
  - Goal_apply proof_of_worm_battle_entail_wit_4_1_split_goal_4.
  - Goal_apply proof_of_worm_battle_entail_wit_4_1_split_goal_5.
  - Goal_apply proof_of_worm_battle_entail_wit_4_1_split_goal_6.
Qed.

Lemma proof_of_worm_battle_entail_wit_4_2 : worm_battle_entail_wit_4_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hs:step=m) by lia.
  assert (Ht:tail=m) by lia.
  rewrite Hs, Ht in *.
  Exists ls rs cs (@nil Z) head0 head1 m head2 growth m 0.
  split_pure_spatial.
  - rewrite !IntArray.undef_seg_empty.
    rewrite (IntArray.seg_empty final 0 0).
    unfold IntArray.full, IntArray.seg, IntArray.undef_full, IntArray.undef_seg, indexed_full, indexed_undef_full.
    replace (n+m-0) with (n+m) by lia.
    LLM_pre_process ltac:(lia || int_auto).
    all: cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity; try exact I.
    + intros x y [H _]. contradiction.

Qed.

Lemma proof_of_worm_battle_entail_wit_5_1_split_goal_1 : worm_battle_entail_wit_5_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold WormCandidates.
  split.
  - left. split; [lia | reflexivity].
  - split.
    + left. split; [lia | reflexivity].
    + left. split; [lia | reflexivity].
Qed.

Lemma proof_of_worm_battle_entail_wit_5_1_split_goal_2 : worm_battle_entail_wit_5_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH30 head2 (conj PreH23 PreH4)) as Hb.
  destruct Hb as [[Ha Hb] Hc]. lia.
Qed.

Lemma proof_of_worm_battle_entail_wit_5_1_split_goal_3 : worm_battle_entail_wit_5_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH30 head2 (conj PreH23 PreH4)) as Hb.
  destruct Hb as [[Ha Hb] Hc]. lia.
Qed.

Lemma proof_of_worm_battle_entail_wit_5_1_split_goal_4 : worm_battle_entail_wit_5_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH30 head1 (conj PreH21 PreH5)) as Hb.
  destruct Hb as [[Ha Hb] Hc]. lia.
Qed.

Lemma proof_of_worm_battle_entail_wit_5_1_split_goal_5 : worm_battle_entail_wit_5_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH30 head1 (conj PreH21 PreH5)) as Hb.
  destruct Hb as [[Ha Hb] Hc]. lia.
Qed.

Lemma proof_of_worm_battle_entail_wit_5_1_split_goal_6 : worm_battle_entail_wit_5_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH17 head0 (conj PreH19 PreH6)) as Hb. lia.
Qed.

Lemma proof_of_worm_battle_entail_wit_5_1_split_goal_7 : worm_battle_entail_wit_5_1_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH17 head0 (conj PreH19 PreH6)) as Hb. lia.
Qed.

Lemma proof_of_worm_battle_entail_wit_5_1 : worm_battle_entail_wit_5_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_worm_battle_entail_wit_5_1_split_goal_1.
  - Goal_apply proof_of_worm_battle_entail_wit_5_1_split_goal_2.
  - Goal_apply proof_of_worm_battle_entail_wit_5_1_split_goal_3.
  - Goal_apply proof_of_worm_battle_entail_wit_5_1_split_goal_4.
  - Goal_apply proof_of_worm_battle_entail_wit_5_1_split_goal_5.
  - Goal_apply proof_of_worm_battle_entail_wit_5_1_split_goal_6.
  - Goal_apply proof_of_worm_battle_entail_wit_5_1_split_goal_7.
Qed.

Lemma proof_of_worm_battle_entail_wit_5_2_split_goal_1 : worm_battle_entail_wit_5_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold WormCandidates.
  split.
  - right. split; [lia | reflexivity].
  - split.
    + left. split; [lia | reflexivity].
    + left. split; [lia | reflexivity].
Qed.

Lemma proof_of_worm_battle_entail_wit_5_2_split_goal_2 : worm_battle_entail_wit_5_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH30 head2 (conj PreH23 PreH4)) as Hb.
  destruct Hb as [[Ha Hb] Hc]. lia.
Qed.

Lemma proof_of_worm_battle_entail_wit_5_2_split_goal_3 : worm_battle_entail_wit_5_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH30 head2 (conj PreH23 PreH4)) as Hb.
  destruct Hb as [[Ha Hb] Hc]. lia.
Qed.

Lemma proof_of_worm_battle_entail_wit_5_2_split_goal_4 : worm_battle_entail_wit_5_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH30 head1 (conj PreH21 PreH5)) as Hb.
  destruct Hb as [[Ha Hb] Hc]. lia.
Qed.

Lemma proof_of_worm_battle_entail_wit_5_2_split_goal_5 : worm_battle_entail_wit_5_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH30 head1 (conj PreH21 PreH5)) as Hb.
  destruct Hb as [[Ha Hb] Hc]. lia.
Qed.

Lemma proof_of_worm_battle_entail_wit_5_2 : worm_battle_entail_wit_5_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_worm_battle_entail_wit_5_2_split_goal_1.
  - Goal_apply proof_of_worm_battle_entail_wit_5_2_split_goal_2.
  - Goal_apply proof_of_worm_battle_entail_wit_5_2_split_goal_3.
  - Goal_apply proof_of_worm_battle_entail_wit_5_2_split_goal_4.
  - Goal_apply proof_of_worm_battle_entail_wit_5_2_split_goal_5.
Qed.

Lemma proof_of_worm_battle_entail_wit_5_3_split_goal_1 : worm_battle_entail_wit_5_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold WormCandidates.
  split.
  - left. split; [lia | reflexivity].
  - split.
    + right. split; [lia | reflexivity].
    + left. split; [lia | reflexivity].
Qed.

Lemma proof_of_worm_battle_entail_wit_5_3_split_goal_2 : worm_battle_entail_wit_5_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH30 head2 (conj PreH23 PreH4)) as Hb.
  destruct Hb as [[Ha Hb] Hc]. lia.
Qed.

Lemma proof_of_worm_battle_entail_wit_5_3_split_goal_3 : worm_battle_entail_wit_5_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH30 head2 (conj PreH23 PreH4)) as Hb.
  destruct Hb as [[Ha Hb] Hc]. lia.
Qed.

Lemma proof_of_worm_battle_entail_wit_5_3_split_goal_4 : worm_battle_entail_wit_5_3_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH17 head0 (conj PreH19 PreH6)) as Hb. lia.
Qed.

Lemma proof_of_worm_battle_entail_wit_5_3_split_goal_5 : worm_battle_entail_wit_5_3_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH17 head0 (conj PreH19 PreH6)) as Hb. lia.
Qed.

Lemma proof_of_worm_battle_entail_wit_5_3 : worm_battle_entail_wit_5_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_worm_battle_entail_wit_5_3_split_goal_1.
  - Goal_apply proof_of_worm_battle_entail_wit_5_3_split_goal_2.
  - Goal_apply proof_of_worm_battle_entail_wit_5_3_split_goal_3.
  - Goal_apply proof_of_worm_battle_entail_wit_5_3_split_goal_4.
  - Goal_apply proof_of_worm_battle_entail_wit_5_3_split_goal_5.
Qed.

Lemma proof_of_worm_battle_entail_wit_5_4_split_goal_1 : worm_battle_entail_wit_5_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold WormCandidates.
  split.
  - right. split; [lia | reflexivity].
  - split.
    + right. split; [lia | reflexivity].
    + left. split; [lia | reflexivity].
Qed.

Lemma proof_of_worm_battle_entail_wit_5_4_split_goal_2 : worm_battle_entail_wit_5_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH30 head2 (conj PreH23 PreH4)) as Hb.
  destruct Hb as [[Ha Hb] Hc]. lia.
Qed.

Lemma proof_of_worm_battle_entail_wit_5_4_split_goal_3 : worm_battle_entail_wit_5_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH30 head2 (conj PreH23 PreH4)) as Hb.
  destruct Hb as [[Ha Hb] Hc]. lia.
Qed.

Lemma proof_of_worm_battle_entail_wit_5_4 : worm_battle_entail_wit_5_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_worm_battle_entail_wit_5_4_split_goal_1.
  - Goal_apply proof_of_worm_battle_entail_wit_5_4_split_goal_2.
  - Goal_apply proof_of_worm_battle_entail_wit_5_4_split_goal_3.
Qed.

Lemma proof_of_worm_battle_entail_wit_5_5_split_goal_1 : worm_battle_entail_wit_5_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  unfold WormCandidates.
  split.
  - left; split; [lia | reflexivity].
  - split.
    + left; split; [lia | reflexivity].
    + right; split; [lia | reflexivity].
Qed.

Lemma proof_of_worm_battle_entail_wit_5_5_split_goal_2 : worm_battle_entail_wit_5_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH30 head1 ltac:(lia)) as Hb.
  lia.
Qed.

Lemma proof_of_worm_battle_entail_wit_5_5_split_goal_3 : worm_battle_entail_wit_5_5_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH30 head1 ltac:(lia)) as Hb.
  lia.
Qed.

Lemma proof_of_worm_battle_entail_wit_5_5_split_goal_4 : worm_battle_entail_wit_5_5_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH17 head0 ltac:(lia)) as Hb.
  lia.
Qed.

Lemma proof_of_worm_battle_entail_wit_5_5_split_goal_5 : worm_battle_entail_wit_5_5_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH17 head0 ltac:(lia)) as Hb.
  lia.
Qed.

Lemma proof_of_worm_battle_entail_wit_5_5 : worm_battle_entail_wit_5_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_worm_battle_entail_wit_5_5_split_goal_1.
  - Goal_apply proof_of_worm_battle_entail_wit_5_5_split_goal_2.
  - Goal_apply proof_of_worm_battle_entail_wit_5_5_split_goal_3.
  - Goal_apply proof_of_worm_battle_entail_wit_5_5_split_goal_4.
  - Goal_apply proof_of_worm_battle_entail_wit_5_5_split_goal_5.
Qed.

Lemma proof_of_worm_battle_entail_wit_5_6_split_goal_1 : worm_battle_entail_wit_5_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  unfold WormCandidates.
  split.
  - right; split; [lia | reflexivity].
  - split.
    + left; split; [lia | reflexivity].
    + right; split; [lia | reflexivity].
Qed.

Lemma proof_of_worm_battle_entail_wit_5_6_split_goal_2 : worm_battle_entail_wit_5_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH30 head1 ltac:(lia)) as Hb.
  lia.
Qed.

Lemma proof_of_worm_battle_entail_wit_5_6_split_goal_3 : worm_battle_entail_wit_5_6_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH30 head1 ltac:(lia)) as Hb.
  lia.
Qed.

Lemma proof_of_worm_battle_entail_wit_5_6 : worm_battle_entail_wit_5_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_worm_battle_entail_wit_5_6_split_goal_1.
  - Goal_apply proof_of_worm_battle_entail_wit_5_6_split_goal_2.
  - Goal_apply proof_of_worm_battle_entail_wit_5_6_split_goal_3.
Qed.

Lemma proof_of_worm_battle_entail_wit_5_7_split_goal_1 : worm_battle_entail_wit_5_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  unfold WormCandidates.
  split.
  - left; split; [lia | reflexivity].
  - split.
    + right; split; [lia | reflexivity].
    + right; split; [lia | reflexivity].
Qed.

Lemma proof_of_worm_battle_entail_wit_5_7_split_goal_2 : worm_battle_entail_wit_5_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH17 head0 ltac:(lia)) as Hb.
  lia.
Qed.

Lemma proof_of_worm_battle_entail_wit_5_7_split_goal_3 : worm_battle_entail_wit_5_7_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH17 head0 ltac:(lia)) as Hb.
  lia.
Qed.

Lemma proof_of_worm_battle_entail_wit_5_7 : worm_battle_entail_wit_5_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_worm_battle_entail_wit_5_7_split_goal_1.
  - Goal_apply proof_of_worm_battle_entail_wit_5_7_split_goal_2.
  - Goal_apply proof_of_worm_battle_entail_wit_5_7_split_goal_3.
Qed.

Lemma proof_of_worm_battle_entail_wit_6_1_split_goal_1 : worm_battle_entail_wit_6_1_split_goal_1.
Proof.  LLM_pre_process ltac:(idtac).
  assert (Bx:forall i,0<=i<Zlength xs -> -1400000000<=Znth i xs 0).
  { intros i Hi. specialize (PreH25 i ltac:(lia)). lia. }
  assert (By:forall i,0<=i<Zlength ls -> -1400000000<=Znth i ls 0).
  { intros i Hi. specialize (PreH38 i ltac:(lia)). lia. }
  assert (Bz:forall i,0<=i<Zlength rs -> -1400000000<=Znth i rs 0).
  { intros i Hi. specialize (PreH38 i ltac:(lia)). lia. }
  assert (Hv:head0<Zlength xs).
  { eapply (worm_valid_choice__drain_transition xs ls rs head0 head1 head2 a b c); try (exact PreH6); try (exact PreH7); try (exact Bx); try (exact By); try (exact Bz); try lia.
    unfold WormCandidates in *. tauto. }  pose proof (worm_selected_pop__drain_transition xs ls rs head0 head1 head2 a b c growth 0 ltac:(lia) ltac:(lia) ltac:(lia) PreH26 PreH36 PreH37 PreH15 ltac:(left; repeat split; assumption || reflexivity)) as [Hp Hmax].
  cbn in Hp,Hmax.
  pose proof (worm_drain_snoc__drain_transition xs q u v cs fs (WormRemaining xs ls rs head0 head1 head2 growth) (WormRemaining xs ls rs (head0+1) head1 head2 growth) (a+growth) PreH50 PreH52 PreH51 Hp Hmax) as [Hd [Hr [Hcross Hsub]]].
  rewrite <- PreH42 in H. exact (Hcross x y H).
Qed.

Lemma proof_of_worm_battle_entail_wit_6_1_split_goal_2 : worm_battle_entail_wit_6_1_split_goal_2.
Proof.  LLM_pre_process ltac:(idtac).
  assert (Bx:forall i,0<=i<Zlength xs -> -1400000000<=Znth i xs 0).
  { intros i Hi. specialize (PreH25 i ltac:(lia)). lia. }
  assert (By:forall i,0<=i<Zlength ls -> -1400000000<=Znth i ls 0).
  { intros i Hi. specialize (PreH38 i ltac:(lia)). lia. }
  assert (Bz:forall i,0<=i<Zlength rs -> -1400000000<=Znth i rs 0).
  { intros i Hi. specialize (PreH38 i ltac:(lia)). lia. }
  assert (Hv:head0<Zlength xs).
  { eapply (worm_valid_choice__drain_transition xs ls rs head0 head1 head2 a b c); try (exact PreH6); try (exact PreH7); try (exact Bx); try (exact By); try (exact Bz); try lia.
    unfold WormCandidates in *. tauto. }  pose proof (worm_selected_pop__drain_transition xs ls rs head0 head1 head2 a b c growth 0 ltac:(lia) ltac:(lia) ltac:(lia) PreH26 PreH36 PreH37 PreH15 ltac:(left; repeat split; assumption || reflexivity)) as [Hp Hmax].
  cbn in Hp,Hmax.
  pose proof (worm_drain_snoc__drain_transition xs q u v cs fs (WormRemaining xs ls rs head0 head1 head2 growth) (WormRemaining xs ls rs (head0+1) head1 head2 growth) (a+growth) PreH50 PreH52 PreH51 Hp Hmax) as [Hd [Hr [Hcross Hsub]]].
  rewrite <- PreH42. exact Hr.
Qed.

Lemma proof_of_worm_battle_entail_wit_6_1_split_goal_3 : worm_battle_entail_wit_6_1_split_goal_3.
Proof.  LLM_pre_process ltac:(idtac).
  assert (Bx:forall i,0<=i<Zlength xs -> -1400000000<=Znth i xs 0).
  { intros i Hi. specialize (PreH25 i ltac:(lia)). lia. }
  assert (By:forall i,0<=i<Zlength ls -> -1400000000<=Znth i ls 0).
  { intros i Hi. specialize (PreH38 i ltac:(lia)). lia. }
  assert (Bz:forall i,0<=i<Zlength rs -> -1400000000<=Znth i rs 0).
  { intros i Hi. specialize (PreH38 i ltac:(lia)). lia. }
  assert (Hv:head0<Zlength xs).
  { eapply (worm_valid_choice__drain_transition xs ls rs head0 head1 head2 a b c); try (exact PreH6); try (exact PreH7); try (exact Bx); try (exact By); try (exact Bz); try lia.
    unfold WormCandidates in *. tauto. }  pose proof (worm_selected_pop__drain_transition xs ls rs head0 head1 head2 a b c growth 0 ltac:(lia) ltac:(lia) ltac:(lia) PreH26 PreH36 PreH37 PreH15 ltac:(left; repeat split; assumption || reflexivity)) as [Hp Hmax].
  cbn in Hp,Hmax.
  pose proof (worm_drain_snoc__drain_transition xs q u v cs fs (WormRemaining xs ls rs head0 head1 head2 growth) (WormRemaining xs ls rs (head0+1) head1 head2 growth) (a+growth) PreH50 PreH52 PreH51 Hp Hmax) as [Hd [Hr [Hcross Hsub]]].
  rewrite <- PreH42. exact Hd.
Qed.

Lemma proof_of_worm_battle_entail_wit_6_1_split_goal_4 : worm_battle_entail_wit_6_1_split_goal_4.
Proof.  LLM_pre_process ltac:(idtac).
  assert (Bx:forall i,0<=i<Zlength xs -> -1400000000<=Znth i xs 0).
  { intros i Hi. specialize (PreH25 i ltac:(lia)). lia. }
  assert (By:forall i,0<=i<Zlength ls -> -1400000000<=Znth i ls 0).
  { intros i Hi. specialize (PreH38 i ltac:(lia)). lia. }
  assert (Bz:forall i,0<=i<Zlength rs -> -1400000000<=Znth i rs 0).
  { intros i Hi. specialize (PreH38 i ltac:(lia)). lia. }
  assert (Hv:head0<Zlength xs).
  { eapply (worm_valid_choice__drain_transition xs ls rs head0 head1 head2 a b c); try (exact PreH6); try (exact PreH7); try (exact Bx); try (exact By); try (exact Bz); try lia.
    unfold WormCandidates in *. tauto. }  pose proof (worm_selected_pop__drain_transition xs ls rs head0 head1 head2 a b c growth 0 ltac:(lia) ltac:(lia) ltac:(lia) PreH26 PreH36 PreH37 PreH15 ltac:(left; repeat split; assumption || reflexivity)) as [Hp Hmax].
  cbn in Hp,Hmax.
  pose proof (worm_drain_snoc__drain_transition xs q u v cs fs (WormRemaining xs ls rs head0 head1 head2 growth) (WormRemaining xs ls rs (head0+1) head1 head2 growth) (a+growth) PreH50 PreH52 PreH51 Hp Hmax) as [Hd [Hr [Hcross Hsub]]].
  rewrite <- PreH42 in H. apply PreH39. apply Hsub. exact H.
Qed.

Lemma proof_of_worm_battle_entail_wit_6_1_split_goal_5 : worm_battle_entail_wit_6_1_split_goal_5.
Proof.  LLM_pre_process ltac:(idtac).
  assert (Bx:forall i,0<=i<Zlength xs -> -1400000000<=Znth i xs 0).
  { intros i Hi. specialize (PreH25 i ltac:(lia)). lia. }
  assert (By:forall i,0<=i<Zlength ls -> -1400000000<=Znth i ls 0).
  { intros i Hi. specialize (PreH38 i ltac:(lia)). lia. }
  assert (Bz:forall i,0<=i<Zlength rs -> -1400000000<=Znth i rs 0).
  { intros i Hi. specialize (PreH38 i ltac:(lia)). lia. }
  assert (Hv:head0<Zlength xs).
  { eapply (worm_valid_choice__drain_transition xs ls rs head0 head1 head2 a b c); try (exact PreH6); try (exact PreH7); try (exact Bx); try (exact By); try (exact Bz); try lia.
    unfold WormCandidates in *. tauto. }
  lia.
Qed.

Lemma proof_of_worm_battle_entail_wit_6_1 : worm_battle_entail_wit_6_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_worm_battle_entail_wit_6_1_split_goal_1.
  - Goal_apply proof_of_worm_battle_entail_wit_6_1_split_goal_2.
  - Goal_apply proof_of_worm_battle_entail_wit_6_1_split_goal_3.
  - Goal_apply proof_of_worm_battle_entail_wit_6_1_split_goal_4.
  - Goal_apply proof_of_worm_battle_entail_wit_6_1_split_goal_5.
Qed.

Lemma proof_of_worm_battle_entail_wit_6_2_split_goal_1 : worm_battle_entail_wit_6_2_split_goal_1.
Proof.  LLM_pre_process ltac:(idtac).
  assert (Bx:forall i,0<=i<Zlength xs -> -1400000000<=Znth i xs 0).
  { intros i Hi. specialize (PreH26 i ltac:(lia)). lia. }
  assert (By:forall i,0<=i<Zlength ls -> -1400000000<=Znth i ls 0).
  { intros i Hi. specialize (PreH39 i ltac:(lia)). lia. }
  assert (Bz:forall i,0<=i<Zlength rs -> -1400000000<=Znth i rs 0).
  { intros i Hi. specialize (PreH39 i ltac:(lia)). lia. }
  assert (Hv:head1<Zlength ls).
  { eapply (worm_valid_choice__drain_transition ls xs rs head1 head0 head2 b a c); try (exact PreH7); try (exact PreH8); try (exact Bx); try (exact By); try (exact Bz); try lia.
    unfold WormCandidates in *. tauto. }  pose proof (worm_selected_pop__drain_transition xs ls rs head0 head1 head2 a b c growth 1 ltac:(lia) ltac:(lia) ltac:(lia) PreH27 PreH37 PreH38 PreH16 ltac:(right; left; repeat split; assumption || reflexivity)) as [Hp Hmax].
  cbn in Hp,Hmax.
  pose proof (worm_drain_snoc__drain_transition xs q u v cs fs (WormRemaining xs ls rs head0 head1 head2 growth) (WormRemaining xs ls rs head0 (head1+1) head2 growth) (b+growth) PreH51 PreH53 PreH52 Hp Hmax) as [Hd [Hr [Hcross Hsub]]].
  rewrite <- PreH43 in H. exact (Hcross x y H).
Qed.

Lemma proof_of_worm_battle_entail_wit_6_2_split_goal_2 : worm_battle_entail_wit_6_2_split_goal_2.
Proof.  LLM_pre_process ltac:(idtac).
  assert (Bx:forall i,0<=i<Zlength xs -> -1400000000<=Znth i xs 0).
  { intros i Hi. specialize (PreH26 i ltac:(lia)). lia. }
  assert (By:forall i,0<=i<Zlength ls -> -1400000000<=Znth i ls 0).
  { intros i Hi. specialize (PreH39 i ltac:(lia)). lia. }
  assert (Bz:forall i,0<=i<Zlength rs -> -1400000000<=Znth i rs 0).
  { intros i Hi. specialize (PreH39 i ltac:(lia)). lia. }
  assert (Hv:head1<Zlength ls).
  { eapply (worm_valid_choice__drain_transition ls xs rs head1 head0 head2 b a c); try (exact PreH7); try (exact PreH8); try (exact Bx); try (exact By); try (exact Bz); try lia.
    unfold WormCandidates in *. tauto. }  pose proof (worm_selected_pop__drain_transition xs ls rs head0 head1 head2 a b c growth 1 ltac:(lia) ltac:(lia) ltac:(lia) PreH27 PreH37 PreH38 PreH16 ltac:(right; left; repeat split; assumption || reflexivity)) as [Hp Hmax].
  cbn in Hp,Hmax.
  pose proof (worm_drain_snoc__drain_transition xs q u v cs fs (WormRemaining xs ls rs head0 head1 head2 growth) (WormRemaining xs ls rs head0 (head1+1) head2 growth) (b+growth) PreH51 PreH53 PreH52 Hp Hmax) as [Hd [Hr [Hcross Hsub]]].
  rewrite <- PreH43. exact Hr.
Qed.

Lemma proof_of_worm_battle_entail_wit_6_2_split_goal_3 : worm_battle_entail_wit_6_2_split_goal_3.
Proof.  LLM_pre_process ltac:(idtac).
  assert (Bx:forall i,0<=i<Zlength xs -> -1400000000<=Znth i xs 0).
  { intros i Hi. specialize (PreH26 i ltac:(lia)). lia. }
  assert (By:forall i,0<=i<Zlength ls -> -1400000000<=Znth i ls 0).
  { intros i Hi. specialize (PreH39 i ltac:(lia)). lia. }
  assert (Bz:forall i,0<=i<Zlength rs -> -1400000000<=Znth i rs 0).
  { intros i Hi. specialize (PreH39 i ltac:(lia)). lia. }
  assert (Hv:head1<Zlength ls).
  { eapply (worm_valid_choice__drain_transition ls xs rs head1 head0 head2 b a c); try (exact PreH7); try (exact PreH8); try (exact Bx); try (exact By); try (exact Bz); try lia.
    unfold WormCandidates in *. tauto. }  pose proof (worm_selected_pop__drain_transition xs ls rs head0 head1 head2 a b c growth 1 ltac:(lia) ltac:(lia) ltac:(lia) PreH27 PreH37 PreH38 PreH16 ltac:(right; left; repeat split; assumption || reflexivity)) as [Hp Hmax].
  cbn in Hp,Hmax.
  pose proof (worm_drain_snoc__drain_transition xs q u v cs fs (WormRemaining xs ls rs head0 head1 head2 growth) (WormRemaining xs ls rs head0 (head1+1) head2 growth) (b+growth) PreH51 PreH53 PreH52 Hp Hmax) as [Hd [Hr [Hcross Hsub]]].
  rewrite <- PreH43. exact Hd.
Qed.

Lemma proof_of_worm_battle_entail_wit_6_2_split_goal_4 : worm_battle_entail_wit_6_2_split_goal_4.
Proof.  LLM_pre_process ltac:(idtac).
  assert (Bx:forall i,0<=i<Zlength xs -> -1400000000<=Znth i xs 0).
  { intros i Hi. specialize (PreH26 i ltac:(lia)). lia. }
  assert (By:forall i,0<=i<Zlength ls -> -1400000000<=Znth i ls 0).
  { intros i Hi. specialize (PreH39 i ltac:(lia)). lia. }
  assert (Bz:forall i,0<=i<Zlength rs -> -1400000000<=Znth i rs 0).
  { intros i Hi. specialize (PreH39 i ltac:(lia)). lia. }
  assert (Hv:head1<Zlength ls).
  { eapply (worm_valid_choice__drain_transition ls xs rs head1 head0 head2 b a c); try (exact PreH7); try (exact PreH8); try (exact Bx); try (exact By); try (exact Bz); try lia.
    unfold WormCandidates in *. tauto. }  pose proof (worm_selected_pop__drain_transition xs ls rs head0 head1 head2 a b c growth 1 ltac:(lia) ltac:(lia) ltac:(lia) PreH27 PreH37 PreH38 PreH16 ltac:(right; left; repeat split; assumption || reflexivity)) as [Hp Hmax].
  cbn in Hp,Hmax.
  pose proof (worm_drain_snoc__drain_transition xs q u v cs fs (WormRemaining xs ls rs head0 head1 head2 growth) (WormRemaining xs ls rs head0 (head1+1) head2 growth) (b+growth) PreH51 PreH53 PreH52 Hp Hmax) as [Hd [Hr [Hcross Hsub]]].
  rewrite <- PreH43 in H. apply PreH40. apply Hsub. exact H.
Qed.

Lemma proof_of_worm_battle_entail_wit_6_2_split_goal_5 : worm_battle_entail_wit_6_2_split_goal_5.
Proof.  LLM_pre_process ltac:(idtac).
  assert (Bx:forall i,0<=i<Zlength xs -> -1400000000<=Znth i xs 0).
  { intros i Hi. specialize (PreH26 i ltac:(lia)). lia. }
  assert (By:forall i,0<=i<Zlength ls -> -1400000000<=Znth i ls 0).
  { intros i Hi. specialize (PreH39 i ltac:(lia)). lia. }
  assert (Bz:forall i,0<=i<Zlength rs -> -1400000000<=Znth i rs 0).
  { intros i Hi. specialize (PreH39 i ltac:(lia)). lia. }
  assert (Hv:head1<Zlength ls).
  { eapply (worm_valid_choice__drain_transition ls xs rs head1 head0 head2 b a c); try (exact PreH7); try (exact PreH8); try (exact Bx); try (exact By); try (exact Bz); try lia.
    unfold WormCandidates in *. tauto. }
  lia.
Qed.

Lemma proof_of_worm_battle_entail_wit_6_2 : worm_battle_entail_wit_6_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_worm_battle_entail_wit_6_2_split_goal_1.
  - Goal_apply proof_of_worm_battle_entail_wit_6_2_split_goal_2.
  - Goal_apply proof_of_worm_battle_entail_wit_6_2_split_goal_3.
  - Goal_apply proof_of_worm_battle_entail_wit_6_2_split_goal_4.
  - Goal_apply proof_of_worm_battle_entail_wit_6_2_split_goal_5.
Qed.

Lemma proof_of_worm_battle_entail_wit_6_3_split_goal_1 : worm_battle_entail_wit_6_3_split_goal_1.
Proof.  LLM_pre_process ltac:(idtac).
  assert (Bx:forall i,0<=i<Zlength xs -> -1400000000<=Znth i xs 0).
  { intros i Hi. specialize (PreH26 i ltac:(lia)). lia. }
  assert (By:forall i,0<=i<Zlength ls -> -1400000000<=Znth i ls 0).
  { intros i Hi. specialize (PreH39 i ltac:(lia)). lia. }
  assert (Bz:forall i,0<=i<Zlength rs -> -1400000000<=Znth i rs 0).
  { intros i Hi. specialize (PreH39 i ltac:(lia)). lia. }
  assert (Hv:head2<Zlength rs).
  { eapply (worm_valid_choice__drain_transition rs xs ls head2 head0 head1 c a b); try (exact PreH7); try (exact PreH8); try (exact Bx); try (exact By); try (exact Bz); try lia.
    unfold WormCandidates in *. tauto. }  pose proof (worm_selected_pop__drain_transition xs ls rs head0 head1 head2 a b c growth 2 ltac:(lia) ltac:(lia) ltac:(lia) PreH27 PreH37 PreH38 PreH16 ltac:(right; right; repeat split; assumption || reflexivity)) as [Hp Hmax].
  cbn in Hp,Hmax.
  pose proof (worm_drain_snoc__drain_transition xs q u v cs fs (WormRemaining xs ls rs head0 head1 head2 growth) (WormRemaining xs ls rs head0 head1 (head2+1) growth) (c+growth) PreH51 PreH53 PreH52 Hp Hmax) as [Hd [Hr [Hcross Hsub]]].
  rewrite <- PreH43 in H. exact (Hcross x y H).
Qed.

Lemma proof_of_worm_battle_entail_wit_6_3_split_goal_2 : worm_battle_entail_wit_6_3_split_goal_2.
Proof.  LLM_pre_process ltac:(idtac).
  assert (Bx:forall i,0<=i<Zlength xs -> -1400000000<=Znth i xs 0).
  { intros i Hi. specialize (PreH26 i ltac:(lia)). lia. }
  assert (By:forall i,0<=i<Zlength ls -> -1400000000<=Znth i ls 0).
  { intros i Hi. specialize (PreH39 i ltac:(lia)). lia. }
  assert (Bz:forall i,0<=i<Zlength rs -> -1400000000<=Znth i rs 0).
  { intros i Hi. specialize (PreH39 i ltac:(lia)). lia. }
  assert (Hv:head2<Zlength rs).
  { eapply (worm_valid_choice__drain_transition rs xs ls head2 head0 head1 c a b); try (exact PreH7); try (exact PreH8); try (exact Bx); try (exact By); try (exact Bz); try lia.
    unfold WormCandidates in *. tauto. }  pose proof (worm_selected_pop__drain_transition xs ls rs head0 head1 head2 a b c growth 2 ltac:(lia) ltac:(lia) ltac:(lia) PreH27 PreH37 PreH38 PreH16 ltac:(right; right; repeat split; assumption || reflexivity)) as [Hp Hmax].
  cbn in Hp,Hmax.
  pose proof (worm_drain_snoc__drain_transition xs q u v cs fs (WormRemaining xs ls rs head0 head1 head2 growth) (WormRemaining xs ls rs head0 head1 (head2+1) growth) (c+growth) PreH51 PreH53 PreH52 Hp Hmax) as [Hd [Hr [Hcross Hsub]]].
  rewrite <- PreH43. exact Hr.
Qed.

Lemma proof_of_worm_battle_entail_wit_6_3_split_goal_3 : worm_battle_entail_wit_6_3_split_goal_3.
Proof.  LLM_pre_process ltac:(idtac).
  assert (Bx:forall i,0<=i<Zlength xs -> -1400000000<=Znth i xs 0).
  { intros i Hi. specialize (PreH26 i ltac:(lia)). lia. }
  assert (By:forall i,0<=i<Zlength ls -> -1400000000<=Znth i ls 0).
  { intros i Hi. specialize (PreH39 i ltac:(lia)). lia. }
  assert (Bz:forall i,0<=i<Zlength rs -> -1400000000<=Znth i rs 0).
  { intros i Hi. specialize (PreH39 i ltac:(lia)). lia. }
  assert (Hv:head2<Zlength rs).
  { eapply (worm_valid_choice__drain_transition rs xs ls head2 head0 head1 c a b); try (exact PreH7); try (exact PreH8); try (exact Bx); try (exact By); try (exact Bz); try lia.
    unfold WormCandidates in *. tauto. }  pose proof (worm_selected_pop__drain_transition xs ls rs head0 head1 head2 a b c growth 2 ltac:(lia) ltac:(lia) ltac:(lia) PreH27 PreH37 PreH38 PreH16 ltac:(right; right; repeat split; assumption || reflexivity)) as [Hp Hmax].
  cbn in Hp,Hmax.
  pose proof (worm_drain_snoc__drain_transition xs q u v cs fs (WormRemaining xs ls rs head0 head1 head2 growth) (WormRemaining xs ls rs head0 head1 (head2+1) growth) (c+growth) PreH51 PreH53 PreH52 Hp Hmax) as [Hd [Hr [Hcross Hsub]]].
  rewrite <- PreH43. exact Hd.
Qed.

Lemma proof_of_worm_battle_entail_wit_6_3_split_goal_4 : worm_battle_entail_wit_6_3_split_goal_4.
Proof.  LLM_pre_process ltac:(idtac).
  assert (Bx:forall i,0<=i<Zlength xs -> -1400000000<=Znth i xs 0).
  { intros i Hi. specialize (PreH26 i ltac:(lia)). lia. }
  assert (By:forall i,0<=i<Zlength ls -> -1400000000<=Znth i ls 0).
  { intros i Hi. specialize (PreH39 i ltac:(lia)). lia. }
  assert (Bz:forall i,0<=i<Zlength rs -> -1400000000<=Znth i rs 0).
  { intros i Hi. specialize (PreH39 i ltac:(lia)). lia. }
  assert (Hv:head2<Zlength rs).
  { eapply (worm_valid_choice__drain_transition rs xs ls head2 head0 head1 c a b); try (exact PreH7); try (exact PreH8); try (exact Bx); try (exact By); try (exact Bz); try lia.
    unfold WormCandidates in *. tauto. }  pose proof (worm_selected_pop__drain_transition xs ls rs head0 head1 head2 a b c growth 2 ltac:(lia) ltac:(lia) ltac:(lia) PreH27 PreH37 PreH38 PreH16 ltac:(right; right; repeat split; assumption || reflexivity)) as [Hp Hmax].
  cbn in Hp,Hmax.
  pose proof (worm_drain_snoc__drain_transition xs q u v cs fs (WormRemaining xs ls rs head0 head1 head2 growth) (WormRemaining xs ls rs head0 head1 (head2+1) growth) (c+growth) PreH51 PreH53 PreH52 Hp Hmax) as [Hd [Hr [Hcross Hsub]]].
  rewrite <- PreH43 in H. apply PreH40. apply Hsub. exact H.
Qed.

Lemma proof_of_worm_battle_entail_wit_6_3_split_goal_5 : worm_battle_entail_wit_6_3_split_goal_5.
Proof.  LLM_pre_process ltac:(idtac).
  assert (Bx:forall i,0<=i<Zlength xs -> -1400000000<=Znth i xs 0).
  { intros i Hi. specialize (PreH26 i ltac:(lia)). lia. }
  assert (By:forall i,0<=i<Zlength ls -> -1400000000<=Znth i ls 0).
  { intros i Hi. specialize (PreH39 i ltac:(lia)). lia. }
  assert (Bz:forall i,0<=i<Zlength rs -> -1400000000<=Znth i rs 0).
  { intros i Hi. specialize (PreH39 i ltac:(lia)). lia. }
  assert (Hv:head2<Zlength rs).
  { eapply (worm_valid_choice__drain_transition rs xs ls head2 head0 head1 c a b); try (exact PreH7); try (exact PreH8); try (exact Bx); try (exact By); try (exact Bz); try lia.
    unfold WormCandidates in *. tauto. }
  lia.
Qed.

Lemma proof_of_worm_battle_entail_wit_6_3 : worm_battle_entail_wit_6_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_worm_battle_entail_wit_6_3_split_goal_1.
  - Goal_apply proof_of_worm_battle_entail_wit_6_3_split_goal_2.
  - Goal_apply proof_of_worm_battle_entail_wit_6_3_split_goal_3.
  - Goal_apply proof_of_worm_battle_entail_wit_6_3_split_goal_4.
  - Goal_apply proof_of_worm_battle_entail_wit_6_3_split_goal_5.
Qed.

Lemma proof_of_worm_battle_return_wit_1 : worm_battle_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hrank : rank = n + m) by lia.
  assert (Hh0 : head0 = n) by lia.
  assert (Hh1 : head1 = tail) by lia.
  assert (Hh2 : head2 = tail) by lia.
  assert (Hempty : WormRemaining xs ls rs head0 head1 head2 growth = nil).
  { unfold WormRemaining.
    replace head0 with (Zlength xs) by lia.
    replace head1 with (Zlength ls) by lia.
    replace head2 with (Zlength rs) by lia.
    repeat rewrite Zsublist_nil by lia. reflexivity. }
  rewrite Hempty, app_nil_r in PreH37.
  Exists ls rs cs fs.
  rewrite Hrank, IntArray.undef_seg_empty.
  split_pure_spatial.
  - sep_apply_l_atomic (IntArray.seg_to_full final 0 (n + m) fs).
    replace (final + 0 * sizeof(INT)) with final by lia.
    replace (n + m - 0) with (n + m) by lia.
    cancel.
  - split_pures. dump_pre_spatial.
    split; assumption.
Qed.

Lemma proof_of_earthworms_return_wit_1_split_goal_1 : earthworms_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply worm_result_input_permutation__result_wrappers; eassumption.
Qed.

Lemma proof_of_earthworms_return_wit_1 : earthworms_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_earthworms_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_earthworms_partial_solve_wit_2_pure_split_goal_1 : earthworms_partial_solve_wit_2_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros t Ht.
  specialize (PreH15 t Ht).
  lia.
Qed.

Lemma proof_of_earthworms_partial_solve_wit_2_pure : earthworms_partial_solve_wit_2_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_earthworms_partial_solve_wit_2_pure_split_goal_1.
Qed.

Lemma proof_of_sort_worms_entail_wit_2_split_goal_1 : sort_worms_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec x value) as [Heq | Hneq].
  - subst x. rewrite app_Znth2 by lia. rewrite PreH11.
    replace (value - value) with 0 by lia. reflexivity.
  - rewrite app_Znth1 by lia. apply PreH12. lia.
Qed.

Lemma proof_of_sort_worms_entail_wit_2 : sort_worms_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_sort_worms_entail_wit_2_split_goal_1.
Qed.
