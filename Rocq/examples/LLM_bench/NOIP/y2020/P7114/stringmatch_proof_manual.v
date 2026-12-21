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
From SimpleC.EE.LLM_bench.NOIP.y2020.P7114 Require Import stringmatch_c_program stringmatch_goal.
From SimpleC.EE.LLM_bench.NOIP.y2020.P7114 Require Import stringmatch_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2020.P7114.stringmatch_lib.
Local Open Scope sac.

Lemma proof_of_build_z_entail_wit_1 : build_z_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (cons n nil).
  split_pure_spatial.
  - cancel (CharArray.full s n l).
    cancel (IntArray.undef_seg z 1 n).
    unfold IntArray.full, indexed_full, indexed_seg.
    simpl. unfold IntArray.at_, IntArray.index_addr, StoreIntAsElement.cell, StoreIntAsElement.sizeA. normalize.
    split_pure_spatial; [apply derivable1_refl | split_pures; dump_pre_spatial; (lia || reflexivity)].
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + rewrite Zlength_cons, Zlength_nil. lia.
    + unfold ZPrefixTable. intros offset Hoffset.
      assert (offset = 0) by lia. subst offset.
      unfold Znth. simpl.
      unfold LongestPrefix, PrefixMatch.
      repeat split; try lia; try reflexivity.
Qed.

Lemma proof_of_build_z_entail_wit_2_1_split_goal_1 : build_z_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold ZPrefixTable in *. intros offset Hoffset.
  repeat rewrite Znth_replace_Znth_Diff by (repeat rewrite Zlength_replace_Znth; repeat rewrite Zlength_app; repeat rewrite Zlength_cons; repeat rewrite Zlength_nil; lia).
  rewrite app_Znth1 by lia. apply PreH17; lia.
Qed.

Lemma proof_of_build_z_entail_wit_2_1_split_goal_2 : build_z_entail_wit_2_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Znth_replace_Znth_Same by (repeat rewrite Zlength_replace_Znth; repeat rewrite Zlength_app; repeat rewrite Zlength_cons; repeat rewrite Zlength_nil; lia).
  assert (Hleft : 0 < left) by (destruct (Z.eq_dec left 0); subst; [specialize (PreH14 eq_refl); lia | lia]).
  rewrite Znth_replace_Znth_Same in PreH1 by (repeat rewrite Zlength_replace_Znth; repeat rewrite Zlength_app; repeat rewrite Zlength_cons; repeat rewrite Zlength_nil; lia).
  rewrite app_Znth1 in PreH1 by lia.
  pose proof (proj1 (PreH17 left ltac:(lia))) as Hp.
  pose proof (proj1 (PreH17 (i-left) ltac:(lia))) as Hq.
  eapply z_window_seed__z_copy with (left:=left) (right:=right) (zleft:=Znth left zz 0) (q:=Znth (i-left) zz 0); eauto; lia.
Qed.

Lemma proof_of_build_z_entail_wit_2_1_split_goal_3 : build_z_entail_wit_2_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Znth_replace_Znth_Same by (repeat rewrite Zlength_replace_Znth; repeat rewrite Zlength_app; repeat rewrite Zlength_cons; repeat rewrite Zlength_nil; lia). lia.
Qed.

Lemma proof_of_build_z_entail_wit_2_1_split_goal_4 : build_z_entail_wit_2_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Znth_replace_Znth_Same by (repeat rewrite Zlength_replace_Znth; repeat rewrite Zlength_app; repeat rewrite Zlength_cons; repeat rewrite Zlength_nil; lia). lia.
Qed.

Lemma proof_of_build_z_entail_wit_2_1_split_goal_5 : build_z_entail_wit_2_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).

  repeat rewrite Znth_replace_Znth_Diff by (repeat rewrite Zlength_replace_Znth; repeat rewrite Zlength_app; repeat rewrite Zlength_cons; repeat rewrite Zlength_nil; lia).
  rewrite app_Znth1 by lia. apply PreH15; lia.
Qed.

Lemma proof_of_build_z_entail_wit_2_1_split_goal_6 : build_z_entail_wit_2_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Zlength_replace_Znth.
  rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_build_z_entail_wit_2_1 : build_z_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_build_z_entail_wit_2_1_split_goal_1.
  - Goal_apply proof_of_build_z_entail_wit_2_1_split_goal_2.
  - Goal_apply proof_of_build_z_entail_wit_2_1_split_goal_3.
  - Goal_apply proof_of_build_z_entail_wit_2_1_split_goal_4.
  - Goal_apply proof_of_build_z_entail_wit_2_1_split_goal_5.
  - Goal_apply proof_of_build_z_entail_wit_2_1_split_goal_6.
Qed.

Lemma proof_of_build_z_entail_wit_2_2_split_goal_1 : build_z_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold ZPrefixTable in *. intros offset Hoffset.
  repeat rewrite Znth_replace_Znth_Diff by (repeat rewrite Zlength_replace_Znth; repeat rewrite Zlength_app; repeat rewrite Zlength_cons; repeat rewrite Zlength_nil; lia).
  rewrite app_Znth1 by lia. apply PreH17; lia.
Qed.

Lemma proof_of_build_z_entail_wit_2_2_split_goal_2 : build_z_entail_wit_2_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Znth_replace_Znth_Same by (repeat rewrite Zlength_replace_Znth; repeat rewrite Zlength_app; repeat rewrite Zlength_cons; repeat rewrite Zlength_nil; lia).
  assert (Hleft : 0 < left) by (destruct (Z.eq_dec left 0); subst; [specialize (PreH14 eq_refl); lia | lia]).
  rewrite Znth_replace_Znth_Same in PreH1 by (repeat rewrite Zlength_replace_Znth; repeat rewrite Zlength_app; repeat rewrite Zlength_cons; repeat rewrite Zlength_nil; lia).
  rewrite app_Znth1 in PreH1 by lia.
  pose proof (proj1 (PreH17 left ltac:(lia))) as Hp.
  pose proof (proj1 (PreH17 (i-left) ltac:(lia))) as Hq.
  rewrite app_Znth1 by lia.
  eapply z_window_seed__z_copy with (left:=left) (right:=right) (zleft:=Znth left zz 0) (q:=Znth (i-left) zz 0); eauto.
  unfold PrefixMatch in Hq. intuition lia.
Qed.

Lemma proof_of_build_z_entail_wit_2_2_split_goal_3 : build_z_entail_wit_2_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Znth_replace_Znth_Same by (repeat rewrite Zlength_replace_Znth; repeat rewrite Zlength_app; repeat rewrite Zlength_cons; repeat rewrite Zlength_nil; lia).
  assert (Hleft : 0 < left) by (destruct (Z.eq_dec left 0); subst; [specialize (PreH14 eq_refl); lia | lia]).
  rewrite app_Znth1 by lia.
  pose proof (proj1 (PreH17 (i-left) ltac:(lia))) as Hq.
  unfold PrefixMatch in Hq. tauto.
Qed.

Lemma proof_of_build_z_entail_wit_2_2_split_goal_4 : build_z_entail_wit_2_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).

  repeat rewrite Znth_replace_Znth_Diff by (repeat rewrite Zlength_replace_Znth; repeat rewrite Zlength_app; repeat rewrite Zlength_cons; repeat rewrite Zlength_nil; lia).
  rewrite app_Znth1 by lia. apply PreH15; lia.
Qed.

Lemma proof_of_build_z_entail_wit_2_2_split_goal_5 : build_z_entail_wit_2_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Zlength_replace_Znth.
  rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_build_z_entail_wit_2_2 : build_z_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_build_z_entail_wit_2_2_split_goal_1.
  - Goal_apply proof_of_build_z_entail_wit_2_2_split_goal_2.
  - Goal_apply proof_of_build_z_entail_wit_2_2_split_goal_3.
  - Goal_apply proof_of_build_z_entail_wit_2_2_split_goal_4.
  - Goal_apply proof_of_build_z_entail_wit_2_2_split_goal_5.
Qed.

Lemma proof_of_build_z_entail_wit_2_3_split_goal_1 : build_z_entail_wit_2_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold ZPrefixTable in *. intros offset Hoffset.
  repeat rewrite Znth_replace_Znth_Diff by (repeat rewrite Zlength_replace_Znth; repeat rewrite Zlength_app; repeat rewrite Zlength_cons; repeat rewrite Zlength_nil; lia).
  rewrite app_Znth1 by lia. apply PreH16; lia.
Qed.

Lemma proof_of_build_z_entail_wit_2_3_split_goal_2 : build_z_entail_wit_2_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite append_zero_at__z_copy by assumption.
  unfold PrefixMatch. repeat split; try lia.
  rewrite Z.add_0_r. rewrite !Zsublist_nil by lia. reflexivity.
Qed.

Lemma proof_of_build_z_entail_wit_2_3_split_goal_3 : build_z_entail_wit_2_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite append_zero_at__z_copy by assumption. lia.
Qed.

Lemma proof_of_build_z_entail_wit_2_3_split_goal_4 : build_z_entail_wit_2_3_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite append_zero_at__z_copy by assumption. lia.
Qed.

Lemma proof_of_build_z_entail_wit_2_3_split_goal_5 : build_z_entail_wit_2_3_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
   rewrite app_Znth1 by lia. apply PreH14; lia.
Qed.

Lemma proof_of_build_z_entail_wit_2_3_split_goal_6 : build_z_entail_wit_2_3_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Zlength_replace_Znth.
  rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_build_z_entail_wit_2_3 : build_z_entail_wit_2_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_build_z_entail_wit_2_3_split_goal_1.
  - Goal_apply proof_of_build_z_entail_wit_2_3_split_goal_2.
  - Goal_apply proof_of_build_z_entail_wit_2_3_split_goal_3.
  - Goal_apply proof_of_build_z_entail_wit_2_3_split_goal_4.
  - Goal_apply proof_of_build_z_entail_wit_2_3_split_goal_5.
  - Goal_apply proof_of_build_z_entail_wit_2_3_split_goal_6.
Qed.

Lemma proof_of_build_z_entail_wit_3_split_goal_1 : build_z_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold ZPrefixTable in *. intros offset Hoffset.
  rewrite Znth_replace_Znth_Diff by lia. apply PreH19. exact Hoffset.
Qed.

Lemma proof_of_build_z_entail_wit_3_split_goal_2 : build_z_entail_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Znth_replace_Znth_Same by lia.
  eapply prefix_match_extend__z_progress; eauto; lia.
Qed.

Lemma proof_of_build_z_entail_wit_3_split_goal_3 : build_z_entail_wit_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Znth_replace_Znth_Same by lia. lia.
Qed.

Lemma proof_of_build_z_entail_wit_3_split_goal_4 : build_z_entail_wit_3_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Znth_replace_Znth_Same by lia. lia.
Qed.

Lemma proof_of_build_z_entail_wit_3_split_goal_5 : build_z_entail_wit_3_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros. rewrite Znth_replace_Znth_Diff by lia. auto.
Qed.

Lemma proof_of_build_z_entail_wit_3_split_goal_6 : build_z_entail_wit_3_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth. assumption.
Qed.

Lemma proof_of_build_z_entail_wit_3 : build_z_entail_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_build_z_entail_wit_3_split_goal_1.
  - Goal_apply proof_of_build_z_entail_wit_3_split_goal_2.
  - Goal_apply proof_of_build_z_entail_wit_3_split_goal_3.
  - Goal_apply proof_of_build_z_entail_wit_3_split_goal_4.
  - Goal_apply proof_of_build_z_entail_wit_3_split_goal_5.
  - Goal_apply proof_of_build_z_entail_wit_3_split_goal_6.
Qed.

Lemma proof_of_build_z_entail_wit_4_1_split_goal_1 : build_z_entail_wit_4_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold ZPrefixTable.
  intros offset Hoffset.
  destruct (Z_lt_dec offset i) as [Hold | Hnew].
  - match goal with H : ZPrefixTable _ _ i |- _ => apply H; lia end.
  - assert (offset = i) by lia. subst offset.
    unfold LongestPrefix. split; [assumption |].
    left. lia.
Qed.

Lemma proof_of_build_z_entail_wit_4_1 : build_z_entail_wit_4_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_build_z_entail_wit_4_1_split_goal_1.
Qed.

Lemma proof_of_build_z_entail_wit_4_2_split_goal_1 : build_z_entail_wit_4_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold ZPrefixTable.
  intros offset Hoffset.
  destruct (Z_lt_dec offset i) as [Hold | Hnew].
  - match goal with H : ZPrefixTable _ _ i |- _ => apply H; lia end.
  - assert (offset = i) by lia. subst offset.
    unfold LongestPrefix. split; [assumption |].
    right. assumption.
Qed.

Lemma proof_of_build_z_entail_wit_4_2 : build_z_entail_wit_4_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_build_z_entail_wit_4_2_split_goal_1.
Qed.

Lemma proof_of_build_z_entail_wit_4_3_split_goal_1 : build_z_entail_wit_4_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold ZPrefixTable.
  intros offset Hoffset.
  destruct (Z_lt_dec offset i) as [Hold | Hnew].
  - match goal with H : ZPrefixTable _ _ i |- _ => apply H; lia end.
  - assert (offset = i) by lia. subst offset.
    unfold LongestPrefix. split; [assumption |].
    left. lia.
Qed.

Lemma proof_of_build_z_entail_wit_4_3 : build_z_entail_wit_4_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_build_z_entail_wit_4_3_split_goal_1.
Qed.

Lemma proof_of_build_z_entail_wit_4_4_split_goal_1 : build_z_entail_wit_4_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold ZPrefixTable.
  intros offset Hoffset.
  destruct (Z_lt_dec offset i) as [Hold | Hnew].
  - match goal with H : ZPrefixTable _ _ i |- _ => apply H; lia end.
  - assert (offset = i) by lia. subst offset.
    unfold LongestPrefix. split; [assumption |].
    right. assumption.
Qed.

Lemma proof_of_build_z_entail_wit_4_4 : build_z_entail_wit_4_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_build_z_entail_wit_4_4_split_goal_1.
Qed.

Lemma proof_of_build_z_return_wit_1 : build_z_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i = n) by lia. rewrite Hi in *.
  Exists zz.
  split_pure_spatial.
  - rewrite (IntArray.undef_seg_empty z n).
    cancel (CharArray.full s n l).
    cancel (IntArray.full z n zz).
    cancel emp.
  - split_pures; dump_pre_spatial; assumption.
Qed.

Lemma proof_of_count_decompositions_safety_wit_45_split_goal_1 : count_decompositions_safety_wit_45_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold PrefixChoiceCounts in PreH26.
  specialize (PreH26 k ltac:(lia)).
  rewrite Z.ltb_irrefl in PreH26.
  rewrite PreH26.
  pose proof (prefixchoices_bounds__threshold_updates l (length-1) k ltac:(lia)).
  lia.
Qed.

Lemma proof_of_count_decompositions_safety_wit_45_split_goal_2 : count_decompositions_safety_wit_45_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold PrefixChoiceCounts in PreH26.
  specialize (PreH26 k ltac:(lia)).
  rewrite Z.ltb_irrefl in PreH26.
  rewrite PreH26.
  pose proof (prefixchoices_bounds__threshold_updates l (length-1) k ltac:(lia)).
  lia.
Qed.

Lemma proof_of_count_decompositions_safety_wit_45 : count_decompositions_safety_wit_45.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_decompositions_safety_wit_45_split_goal_1.
  - Goal_apply proof_of_count_decompositions_safety_wit_45_split_goal_2.
Qed.

Lemma proof_of_count_decompositions_safety_wit_50_split_goal_1 : count_decompositions_safety_wit_50_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold PrefixChoiceCounts in PreH29.
  specialize (PreH29 (Znth repeat_end ss 0) ltac:(lia)).
  assert (Ht : (Z.ltb (Znth repeat_end ss 0) 27) = true) by (apply Z.ltb_lt; lia).
  rewrite Ht in PreH29. rewrite PreH29.
  pose proof (prefixchoices_bounds__threshold_updates l length (Znth repeat_end ss 0) ltac:(lia)).
  assert (Hcube : n * n * n <= 1048576 * 1048576 * 1048576) by nia.
  lia.
Qed.

Lemma proof_of_count_decompositions_safety_wit_50_split_goal_2 : count_decompositions_safety_wit_50_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold PrefixChoiceCounts in PreH29.
  specialize (PreH29 (Znth repeat_end ss 0) ltac:(lia)).
  assert (Ht : (Z.ltb (Znth repeat_end ss 0) 27) = true) by (apply Z.ltb_lt; lia).
  rewrite Ht in PreH29. rewrite PreH29.
  pose proof (prefixchoices_bounds__threshold_updates l length (Znth repeat_end ss 0) ltac:(lia)).
  lia.
Qed.

Lemma proof_of_count_decompositions_safety_wit_50 : count_decompositions_safety_wit_50.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_decompositions_safety_wit_50_split_goal_1.
  - Goal_apply proof_of_count_decompositions_safety_wit_50_split_goal_2.
Qed.

Lemma proof_of_count_decompositions_entail_wit_1_split_goal_1 : count_decompositions_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: reflexivity.
Qed.

Lemma proof_of_count_decompositions_entail_wit_1 : count_decompositions_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_decompositions_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_count_decompositions_entail_wit_2_split_goal_1 : count_decompositions_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (symmetry; apply repeat_Z_tail; lia).
Qed.

Lemma proof_of_count_decompositions_entail_wit_2 : count_decompositions_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_decompositions_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_count_decompositions_entail_wit_3 : count_decompositions_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (j = 26) by lia. subst j.
  replace (n - 1 + 1) with n in * by lia.
  Exists zz (cons 0 nil) (repeat_Z 0 26).
  split_pure_spatial.
  - sep_apply_l_atomic (IntArray.seg_to_full (&("parity")) 0 26 (repeat_Z 0 26)).
    rewrite Z.mul_0_l, Z.add_0_r, Z.sub_0_r.
    sep_apply_l_atomic (IntArray.seg_single suffix_odd n 0).
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + change (1 = n - (n - 1)). lia.
    + reflexivity.
    + rewrite Zsublist_nil by lia. rewrite odd_characters_empty__empty_string_states. assumption.
    + unfold SuffixOddTable. intros offset Hoff.
      assert (offset = n) by lia. subst offset.
      rewrite Z.sub_diag. rewrite Zsublist_nil by lia.
      rewrite odd_characters_empty__empty_string_states. reflexivity.
    + unfold CharacterParities. intros letter Hletter.
      rewrite Zsublist_nil by lia. unfold repeat_Z. rewrite Znth_repeat.
      symmetry. apply character_parity_empty__empty_string_states.
Qed.

Lemma proof_of_count_decompositions_entail_wit_4_1 : count_decompositions_entail_wit_4_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (parity_toggle_suffix__parity_steps l i p _ ltac:(lia)
    (PreH13 i ltac:(lia)) PreH9 ltac:(rewrite PreH6; exact PreH16) eq_refl)
    as [Hp [Hnz [Hz Hb]]].
  rewrite PreH6 in Hp, Hnz, Hz, Hb.
  specialize (Hnz PreH17). rewrite <- PreH12 in Hnz.
  assert (Hss : SuffixOddTable l ((odd + 1)::ss) i).
  { rewrite <- Hnz. rewrite <- PreH6. apply suffix_odd_cons__parity_steps.
    exact PreH15. }
  Exists zz ((odd + 1)::ss)
    (replace_Znth (Znth i l 0-97) (Z.lxor (Znth (Znth i l 0-97) p 0) 1) p).
  replace (i-1+1) with i by lia.
  split_pure_spatial.
  - rewrite (IntArray.seg_unfold suffix_odd i (n+1) ss (odd + 1)).
    sepcon_assoc_change. cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia;
      try (rewrite Zlength_cons; lia);
      try (rewrite Zlength_replace_Znth; assumption).
Qed.

Lemma proof_of_count_decompositions_entail_wit_4_2 : count_decompositions_entail_wit_4_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (parity_toggle_suffix__parity_steps l i p _ ltac:(lia)
    (PreH13 i ltac:(lia)) PreH9 ltac:(rewrite PreH6; exact PreH16) eq_refl)
    as [Hp [Hnz [Hz Hb]]].
  rewrite PreH6 in Hp, Hnz, Hz, Hb.
  specialize (Hz PreH17). rewrite <- PreH12 in Hz.
  assert (Hss : SuffixOddTable l ((odd - 1)::ss) i).
  { rewrite <- Hz. rewrite <- PreH6. apply suffix_odd_cons__parity_steps.
    exact PreH15. }
  Exists zz ((odd - 1)::ss)
    (replace_Znth (Znth i l 0-97) (Z.lxor (Znth (Znth i l 0-97) p 0) 1) p).
  replace (i-1+1) with i by lia.
  split_pure_spatial.
  - rewrite (IntArray.seg_unfold suffix_odd i (n+1) ss (odd - 1)).
    sepcon_assoc_change. cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia;
      try (rewrite Zlength_cons; lia);
      try (rewrite Zlength_replace_Znth; assumption).
Qed.

Lemma proof_of_count_decompositions_entail_wit_5 : count_decompositions_entail_wit_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = -1) by lia. subst i.
  replace (-1 + 1) with 0 in * by lia.
  replace (n - -1) with (n + 1) in * by lia.
  Exists zz ss p.
  rewrite IntArray.undef_seg_empty.
  sep_apply_l_atomic (IntArray.seg_to_full suffix_odd 0 (n+1) ss).
  rewrite Z.mul_0_l, Z.add_0_r, Z.sub_0_r.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; auto; intros; lia.
Qed.

Lemma proof_of_count_decompositions_entail_wit_6_split_goal_1 : count_decompositions_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec c j) as [Heq | Hneq].
  - subst c. rewrite Znth_replace_Znth_Same by lia. reflexivity.
  - rewrite Znth_replace_Znth_Diff by lia. apply PreH15. lia.
Qed.



Lemma proof_of_count_decompositions_entail_wit_6_split_goal_2 : count_decompositions_entail_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Zlength_replace_Znth; assumption.
Qed.

Lemma proof_of_count_decompositions_entail_wit_6 : count_decompositions_entail_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_decompositions_entail_wit_6_split_goal_1.
  - Goal_apply proof_of_count_decompositions_entail_wit_6_split_goal_2.
Qed.

Lemma proof_of_count_decompositions_entail_wit_7_split_goal_1 : count_decompositions_entail_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: match goal with
       | H : forall c : Z, _ -> Znth c ?p 0 = 0 |- Znth ?c ?p 0 = 0 => apply H; lia
       end.
Qed.

Lemma proof_of_count_decompositions_entail_wit_7_split_goal_2 : count_decompositions_entail_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: reflexivity.
Qed.

Lemma proof_of_count_decompositions_entail_wit_7 : count_decompositions_entail_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_decompositions_entail_wit_7_split_goal_1.
  - Goal_apply proof_of_count_decompositions_entail_wit_7_split_goal_2.
Qed.

Lemma proof_of_count_decompositions_entail_wit_8_split_goal_1 : count_decompositions_entail_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (symmetry; apply repeat_Z_tail; lia).
Qed.

Lemma proof_of_count_decompositions_entail_wit_8 : count_decompositions_entail_wit_8.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_decompositions_entail_wit_8_split_goal_1.
Qed.

Lemma proof_of_count_decompositions_entail_wit_9_split_goal_1 : count_decompositions_entail_wit_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (j = 27) by lia. subst j.
  unfold PrefixChoiceCounts. intros threshold Hthreshold.
  assert ((Z.ltb threshold 27) = true) by (apply Z.ltb_lt; lia).
  rewrite H. unfold repeat_Z. rewrite Znth_repeat.
  symmetry. apply prefix_choices_initial__empty_string_states.
Qed.

Lemma proof_of_count_decompositions_entail_wit_9_split_goal_2 : count_decompositions_entail_wit_9_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_count_decompositions_entail_wit_9_split_goal_3 : count_decompositions_entail_wit_9_split_goal_3.
Proof. LLM_pre_process ltac:(lia || int_auto).
  symmetry. apply completed_initial_empty__empty_string_states.
Qed.

Lemma proof_of_count_decompositions_entail_wit_9_split_goal_4 : count_decompositions_entail_wit_9_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_count_decompositions_entail_wit_9_split_goal_5 : count_decompositions_entail_wit_9_split_goal_5.
Proof. LLM_pre_process ltac:(lia || int_auto).
  all: (unfold repeat_Z; rewrite Zlength_correct, repeat_length; lia).
Qed.

Lemma proof_of_count_decompositions_entail_wit_9 : count_decompositions_entail_wit_9.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_decompositions_entail_wit_9_split_goal_1.
  - Goal_apply proof_of_count_decompositions_entail_wit_9_split_goal_2.
  - Goal_apply proof_of_count_decompositions_entail_wit_9_split_goal_3.
  - Goal_apply proof_of_count_decompositions_entail_wit_9_split_goal_4.
  - Goal_apply proof_of_count_decompositions_entail_wit_9_split_goal_5.
Qed.

Lemma proof_of_count_decompositions_entail_wit_10_1_split_goal_1 : count_decompositions_entail_wit_10_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (parity_toggle_prefix__parity_steps l (length-2) p _
    ltac:(lia) (PreH17 (length-2) ltac:(lia)) PreH9 PreH20 eq_refl)
    as [Hp [Hnz [Hz Hb]]].
  specialize (Hnz PreH22).
  replace (length-2+1) with (length-1) in Hnz by lia.
  eapply prefixchoice_counts_below__parity_steps; eauto; lia.
Qed.

Lemma proof_of_count_decompositions_entail_wit_10_1_split_goal_2 : count_decompositions_entail_wit_10_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (parity_toggle_prefix__parity_steps l (length-2) p _
    ltac:(lia) (PreH17 (length-2) ltac:(lia)) PreH9 PreH20 eq_refl)
    as [Hp [Hnz [Hz Hb]]].
  replace (length-2+1) with (length-1) in * by lia.
  exact Hp.
Qed.

Lemma proof_of_count_decompositions_entail_wit_10_1_split_goal_3 : count_decompositions_entail_wit_10_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (parity_toggle_prefix__parity_steps l (length-2) p _
    ltac:(lia) (PreH17 (length-2) ltac:(lia)) PreH9 PreH20 eq_refl)
    as [Hp [Hnz [Hz Hb]]].
  replace (length-2+1) with (length-1) in * by lia.
  specialize (Hnz PreH22). lia.
Qed.

Lemma proof_of_count_decompositions_entail_wit_10_1_split_goal_4 : count_decompositions_entail_wit_10_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (parity_toggle_prefix__parity_steps l (length-2) p _
    ltac:(lia) (PreH17 (length-2) ltac:(lia)) PreH9 PreH20 eq_refl)
    as [Hp [Hnz [Hz Hb]]].
  replace (length-2+1) with (length-1) in * by lia.
  specialize (Hnz PreH22). lia.
Qed.

Lemma proof_of_count_decompositions_entail_wit_10_1_split_goal_5 : count_decompositions_entail_wit_10_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth. exact PreH9.
Qed.

Lemma proof_of_count_decompositions_entail_wit_10_1 : count_decompositions_entail_wit_10_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_decompositions_entail_wit_10_1_split_goal_1.
  - Goal_apply proof_of_count_decompositions_entail_wit_10_1_split_goal_2.
  - Goal_apply proof_of_count_decompositions_entail_wit_10_1_split_goal_3.
  - Goal_apply proof_of_count_decompositions_entail_wit_10_1_split_goal_4.
  - Goal_apply proof_of_count_decompositions_entail_wit_10_1_split_goal_5.
Qed.

Lemma proof_of_count_decompositions_entail_wit_10_2_split_goal_1 : count_decompositions_entail_wit_10_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (parity_toggle_prefix__parity_steps l (length-2) p _
    ltac:(lia) (PreH17 (length-2) ltac:(lia)) PreH9 PreH20 eq_refl)
    as [Hp [Hnz [Hz Hb]]].
  replace (length-2+1) with (length-1) in * by lia.
  specialize (Hz PreH22).
  eapply prefixchoice_counts_below__parity_steps; eauto; lia.
Qed.

Lemma proof_of_count_decompositions_entail_wit_10_2_split_goal_2 : count_decompositions_entail_wit_10_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (parity_toggle_prefix__parity_steps l (length-2) p _
    ltac:(lia) (PreH17 (length-2) ltac:(lia)) PreH9 PreH20 eq_refl)
    as [Hp [Hnz [Hz Hb]]].
  replace (length-2+1) with (length-1) in * by lia.
  exact Hp.
Qed.

Lemma proof_of_count_decompositions_entail_wit_10_2_split_goal_3 : count_decompositions_entail_wit_10_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (parity_toggle_prefix__parity_steps l (length-2) p _
    ltac:(lia) (PreH17 (length-2) ltac:(lia)) PreH9 PreH20 eq_refl)
    as [Hp [Hnz [Hz Hb]]].
  replace (length-2+1) with (length-1) in * by lia.
  specialize (Hz PreH22). lia.
Qed.

Lemma proof_of_count_decompositions_entail_wit_10_2_split_goal_4 : count_decompositions_entail_wit_10_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (parity_toggle_prefix__parity_steps l (length-2) p _
    ltac:(lia) (PreH17 (length-2) ltac:(lia)) PreH9 PreH20 eq_refl)
    as [Hp [Hnz [Hz Hb]]].
  replace (length-2+1) with (length-1) in * by lia.
  specialize (Hz PreH22). lia.
Qed.

Lemma proof_of_count_decompositions_entail_wit_10_2_split_goal_5 : count_decompositions_entail_wit_10_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth. exact PreH9.
Qed.

Lemma proof_of_count_decompositions_entail_wit_10_2 : count_decompositions_entail_wit_10_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_decompositions_entail_wit_10_2_split_goal_1.
  - Goal_apply proof_of_count_decompositions_entail_wit_10_2_split_goal_2.
  - Goal_apply proof_of_count_decompositions_entail_wit_10_2_split_goal_3.
  - Goal_apply proof_of_count_decompositions_entail_wit_10_2_split_goal_4.
  - Goal_apply proof_of_count_decompositions_entail_wit_10_2_split_goal_5.
Qed.

Lemma proof_of_count_decompositions_entail_wit_11_split_goal_1 : count_decompositions_entail_wit_11_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold PrefixChoiceCounts in *.
  intros threshold Hthreshold.
  destruct (Z.eq_dec threshold k) as [Heq|Hneq].
  - subst threshold.
    rewrite Znth_replace_Znth_Same by lia.
    specialize (PreH26 k ltac:(lia)).
    rewrite Z.ltb_irrefl in PreH26.
    assert (Ht : (Z.ltb k (k+1)) = true) by (apply Z.ltb_lt; lia).
    rewrite Ht, PreH26.
    symmetry. apply prefixchoices_step__threshold_updates; lia.
  - rewrite Znth_replace_Znth_Diff by lia.
    rewrite (PreH26 threshold Hthreshold).
    destruct (Z.ltb threshold k) eqn:Hk;
      destruct (Z.ltb threshold (k+1)) eqn:Hnext; auto;
      apply Z.ltb_lt in Hk || apply Z.ltb_ge in Hk;
      apply Z.ltb_lt in Hnext || apply Z.ltb_ge in Hnext; lia.
Qed.

Lemma proof_of_count_decompositions_entail_wit_11_split_goal_2 : count_decompositions_entail_wit_11_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth. exact PreH10.
Qed.

Lemma proof_of_count_decompositions_entail_wit_11 : count_decompositions_entail_wit_11.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_decompositions_entail_wit_11_split_goal_1.
  - Goal_apply proof_of_count_decompositions_entail_wit_11_split_goal_2.
Qed.

Lemma proof_of_count_decompositions_entail_wit_12_split_goal_1 : count_decompositions_entail_wit_12_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (k=27) by lia. subst k. assumption.
Qed.

Lemma proof_of_count_decompositions_entail_wit_12_split_goal_2 : count_decompositions_entail_wit_12_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite <- completed_row_start__count_steps by lia. assumption.
Qed.

Lemma proof_of_count_decompositions_entail_wit_12_split_goal_3 : count_decompositions_entail_wit_12_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with H : SuffixOddTable _ _ _ |- _ =>
    specialize (H length ltac:(lia)); replace (length-0) with length in H by lia;
    rewrite H
  end.
  apply (proj2 (odd_characters_range__count_steps _)).
Qed.

Lemma proof_of_count_decompositions_entail_wit_12_split_goal_4 : count_decompositions_entail_wit_12_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with H : SuffixOddTable _ _ _ |- _ =>
    specialize (H length ltac:(lia)); replace (length-0) with length in H by lia;
    rewrite H
  end.
  apply (proj1 (odd_characters_range__count_steps _)).
Qed.

Lemma proof_of_count_decompositions_entail_wit_12_split_goal_5 : count_decompositions_entail_wit_12_split_goal_5.
Proof. LLM_pre_process ltac:(lia || int_auto). apply repeated_prefix_start__count_steps. Qed.

Lemma proof_of_count_decompositions_entail_wit_12 : count_decompositions_entail_wit_12.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_decompositions_entail_wit_12_split_goal_1.
  - Goal_apply proof_of_count_decompositions_entail_wit_12_split_goal_2.
  - Goal_apply proof_of_count_decompositions_entail_wit_12_split_goal_3.
  - Goal_apply proof_of_count_decompositions_entail_wit_12_split_goal_4.
  - Goal_apply proof_of_count_decompositions_entail_wit_12_split_goal_5.
Qed.

Lemma proof_of_count_decompositions_entail_wit_13_split_goal_1 : count_decompositions_entail_wit_13_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite (table_choice__count_steps l a ss length repeat_end) by (auto; lia).
  match goal with H : answer = CompletedDecompositions _ _ _ |- _ => rewrite H end.
  symmetry. apply completed_cell_step__count_steps; auto; lia.
Qed.

Lemma proof_of_count_decompositions_entail_wit_13_split_goal_2 : count_decompositions_entail_wit_13_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (He : answer + Znth (Znth repeat_end ss 0) a 0 =
    CompletedDecompositions l length (repeat_end+length)).
  { eapply (proof_of_count_decompositions_entail_wit_13_split_goal_1 l n zz ss p a length c odd repeat_end answer); eauto. }
  rewrite He.
  pose proof (completed_count_cube__count_steps l length (repeat_end+length) ltac:(lia)).
  match goal with Hlen : Zlength l = n |- _ => rewrite Hlen in * end. lia.
Qed.

Lemma proof_of_count_decompositions_entail_wit_13_split_goal_3 : count_decompositions_entail_wit_13_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (He : answer + Znth (Znth repeat_end ss 0) a 0 =
    CompletedDecompositions l length (repeat_end+length)).
  { eapply (proof_of_count_decompositions_entail_wit_13_split_goal_1 l n zz ss p a length c odd repeat_end answer); eauto. }
  rewrite He. apply (proj1 (completed_count_cube__count_steps l length (repeat_end+length) ltac:(lia))).
Qed.

Lemma proof_of_count_decompositions_entail_wit_13_split_goal_4 : count_decompositions_entail_wit_13_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with H : SuffixOddTable _ _ _ |- _ =>
    specialize (H (repeat_end+length) ltac:(lia));
    replace (repeat_end+length-0) with (repeat_end+length) in H by lia; rewrite H
  end.
  apply (proj2 (odd_characters_range__count_steps _)).
Qed.

Lemma proof_of_count_decompositions_entail_wit_13_split_goal_5 : count_decompositions_entail_wit_13_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with H : SuffixOddTable _ _ _ |- _ =>
    specialize (H (repeat_end+length) ltac:(lia));
    replace (repeat_end+length-0) with (repeat_end+length) in H by lia; rewrite H
  end.
  apply (proj1 (odd_characters_range__count_steps _)).
Qed.

Lemma proof_of_count_decompositions_entail_wit_13_split_goal_6 : count_decompositions_entail_wit_13_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply repeated_prefix_extend__count_steps with (m:=Znth repeat_end zz 0); try lia; try assumption.
  match goal with H : ZPrefixTable _ _ _ |- _ =>
    specialize (H repeat_end ltac:(lia)); exact (proj1 H)
  end.
Qed.

Lemma proof_of_count_decompositions_entail_wit_13 : count_decompositions_entail_wit_13.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_decompositions_entail_wit_13_split_goal_1.
  - Goal_apply proof_of_count_decompositions_entail_wit_13_split_goal_2.
  - Goal_apply proof_of_count_decompositions_entail_wit_13_split_goal_3.
  - Goal_apply proof_of_count_decompositions_entail_wit_13_split_goal_4.
  - Goal_apply proof_of_count_decompositions_entail_wit_13_split_goal_5.
  - Goal_apply proof_of_count_decompositions_entail_wit_13_split_goal_6.
Qed.

Lemma proof_of_count_decompositions_entail_wit_14_1_split_goal_1 : count_decompositions_entail_wit_14_1_split_goal_1.
Proof. LLM_pre_process ltac:(lia || int_auto). replace (length+1-1) with length by lia. assumption. Qed.

Lemma proof_of_count_decompositions_entail_wit_14_1_split_goal_2 : count_decompositions_entail_wit_14_1_split_goal_2.
Proof. LLM_pre_process ltac:(lia || int_auto). replace (length+1-2) with (length-1) by lia. assumption. Qed.

Lemma proof_of_count_decompositions_entail_wit_14_1_split_goal_3 : count_decompositions_entail_wit_14_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite (table_choice__count_steps l a ss length repeat_end) by (auto; lia).
  match goal with H : answer = CompletedDecompositions _ _ _ |- _ => rewrite H end.
  symmetry. apply completed_row_finish__count_steps; auto; try lia.
Qed.

Lemma proof_of_count_decompositions_entail_wit_14_1_split_goal_4 : count_decompositions_entail_wit_14_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (He : answer + Znth (Znth repeat_end ss 0) a 0 =
    CompletedDecompositions l (length+1) 0).
  { eapply (proof_of_count_decompositions_entail_wit_14_1_split_goal_3 l n zz ss p a length c odd repeat_end answer); eauto. }
  rewrite He.
  pose proof (completed_count_cube__count_steps l (length+1) 0 ltac:(lia)).
  match goal with Hlen : Zlength l = n |- _ => rewrite Hlen in * end. lia.
Qed.

Lemma proof_of_count_decompositions_entail_wit_14_1_split_goal_5 : count_decompositions_entail_wit_14_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (He : answer + Znth (Znth repeat_end ss 0) a 0 =
    CompletedDecompositions l (length+1) 0).
  { eapply (proof_of_count_decompositions_entail_wit_14_1_split_goal_3 l n zz ss p a length c odd repeat_end answer); eauto. }
  rewrite He. apply (proj1 (completed_count_cube__count_steps l (length+1) 0 ltac:(lia))).
Qed.

Lemma proof_of_count_decompositions_entail_wit_14_1_split_goal_6 : count_decompositions_entail_wit_14_1_split_goal_6.
Proof. LLM_pre_process ltac:(lia || int_auto). replace (length+1-2) with (length-1) by lia. assumption. Qed.

Lemma proof_of_count_decompositions_entail_wit_14_1 : count_decompositions_entail_wit_14_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_decompositions_entail_wit_14_1_split_goal_1.
  - Goal_apply proof_of_count_decompositions_entail_wit_14_1_split_goal_2.
  - Goal_apply proof_of_count_decompositions_entail_wit_14_1_split_goal_3.
  - Goal_apply proof_of_count_decompositions_entail_wit_14_1_split_goal_4.
  - Goal_apply proof_of_count_decompositions_entail_wit_14_1_split_goal_5.
  - Goal_apply proof_of_count_decompositions_entail_wit_14_1_split_goal_6.
Qed.

Lemma proof_of_count_decompositions_entail_wit_14_2_split_goal_1 : count_decompositions_entail_wit_14_2_split_goal_1.
Proof. LLM_pre_process ltac:(lia || int_auto). replace (length+1-1) with length by lia. assumption. Qed.

Lemma proof_of_count_decompositions_entail_wit_14_2_split_goal_2 : count_decompositions_entail_wit_14_2_split_goal_2.
Proof. LLM_pre_process ltac:(lia || int_auto). replace (length+1-2) with (length-1) by lia. assumption. Qed.

Lemma proof_of_count_decompositions_entail_wit_14_2_split_goal_3 : count_decompositions_entail_wit_14_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite (table_choice__count_steps l a ss length repeat_end) by (auto; lia).
  match goal with H : answer = CompletedDecompositions _ _ _ |- _ => rewrite H end.
  symmetry. apply completed_row_finish__count_steps; auto; try lia.
  right. exists (Znth repeat_end zz 0). split; [|lia].
  match goal with H : ZPrefixTable _ _ _ |- _ => apply H; lia end.
Qed.

Lemma proof_of_count_decompositions_entail_wit_14_2_split_goal_4 : count_decompositions_entail_wit_14_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (He : answer + Znth (Znth repeat_end ss 0) a 0 =
    CompletedDecompositions l (length+1) 0).
  { eapply (proof_of_count_decompositions_entail_wit_14_2_split_goal_3 l n zz ss p a length c odd repeat_end answer); eauto. }
  rewrite He.
  pose proof (completed_count_cube__count_steps l (length+1) 0 ltac:(lia)).
  match goal with Hlen : Zlength l = n |- _ => rewrite Hlen in * end. lia.
Qed.

Lemma proof_of_count_decompositions_entail_wit_14_2_split_goal_5 : count_decompositions_entail_wit_14_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (He : answer + Znth (Znth repeat_end ss 0) a 0 =
    CompletedDecompositions l (length+1) 0).
  { eapply (proof_of_count_decompositions_entail_wit_14_2_split_goal_3 l n zz ss p a length c odd repeat_end answer); eauto. }
  rewrite He. apply (proj1 (completed_count_cube__count_steps l (length+1) 0 ltac:(lia))).
Qed.

Lemma proof_of_count_decompositions_entail_wit_14_2_split_goal_6 : count_decompositions_entail_wit_14_2_split_goal_6.
Proof. LLM_pre_process ltac:(lia || int_auto). replace (length+1-2) with (length-1) by lia. assumption. Qed.

Lemma proof_of_count_decompositions_entail_wit_14_2 : count_decompositions_entail_wit_14_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_decompositions_entail_wit_14_2_split_goal_1.
  - Goal_apply proof_of_count_decompositions_entail_wit_14_2_split_goal_2.
  - Goal_apply proof_of_count_decompositions_entail_wit_14_2_split_goal_3.
  - Goal_apply proof_of_count_decompositions_entail_wit_14_2_split_goal_4.
  - Goal_apply proof_of_count_decompositions_entail_wit_14_2_split_goal_5.
  - Goal_apply proof_of_count_decompositions_entail_wit_14_2_split_goal_6.
Qed.

Lemma proof_of_count_decompositions_return_wit_1_split_goal_1 : count_decompositions_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst answer. apply completed_to_spec__count_result. lia.
Qed.

Lemma proof_of_count_decompositions_return_wit_1 : count_decompositions_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_decompositions_return_wit_1_split_goal_1.
Qed.
