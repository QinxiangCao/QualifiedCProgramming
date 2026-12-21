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
From SimpleC.EE.LLM_bench.NOIP.y2010.P1514 Require Import water_city_goal.
From SimpleC.EE.LLM_bench.NOIP.y2010.P1514 Require Import water_city_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2010.P1514.water_city_lib.
Local Open Scope sac.

Lemma proof_of_city_fill_selection_entail_wit_1_split_goal_1 : city_fill_selection_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
Qed.

Lemma proof_of_city_fill_selection_entail_wit_1 : city_fill_selection_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_city_fill_selection_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_city_fill_selection_return_wit_1_split_goal_1 : city_fill_selection_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  all: apply PreH8; lia.
Qed.

Lemma proof_of_city_fill_selection_return_wit_1 : city_fill_selection_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_city_fill_selection_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_city_neighbor_safety_wit_18_split_goal_1 : city_neighbor_safety_wit_18_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (Z.mod_pos_bound vertex cols ltac:(lia)).
  rewrite Z.rem_mod_nonneg by lia. lia.
Qed.

Lemma proof_of_city_neighbor_safety_wit_18_split_goal_2 : city_neighbor_safety_wit_18_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (Z.mod_pos_bound vertex cols ltac:(lia)).
  rewrite Z.rem_mod_nonneg by lia. lia.
Qed.

Lemma proof_of_city_neighbor_safety_wit_18 : city_neighbor_safety_wit_18.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_city_neighbor_safety_wit_18_split_goal_1.
  - Goal_apply proof_of_city_neighbor_safety_wit_18_split_goal_2.
Qed.

Lemma proof_of_city_neighbor_return_wit_1_split_goal_1 : city_neighbor_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.rem_mod_nonneg in * by lia.
  unfold CityNeighbor.
  repeat destruct Z.eq_dec; try congruence.
  destruct Z_lt_dec; lia.
Qed.

Lemma proof_of_city_neighbor_return_wit_1 : city_neighbor_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_city_neighbor_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_city_neighbor_return_wit_2_split_goal_1 : city_neighbor_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.rem_mod_nonneg in * by lia.
  pose proof (Z.div_mod vertex cols ltac:(lia)).
  pose proof (Z.mod_pos_bound vertex cols ltac:(lia)).
  assert (vertex / cols < rows) by nia.
  nia.
Qed.

Lemma proof_of_city_neighbor_return_wit_2_split_goal_2 : city_neighbor_return_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.rem_mod_nonneg in * by lia.
  unfold CityNeighbor.
  repeat destruct Z.eq_dec; try congruence.
  destruct Z_lt_dec; lia.
Qed.

Lemma proof_of_city_neighbor_return_wit_2 : city_neighbor_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_city_neighbor_return_wit_2_split_goal_1.
  - Goal_apply proof_of_city_neighbor_return_wit_2_split_goal_2.
Qed.

Lemma proof_of_city_neighbor_return_wit_3_split_goal_1 : city_neighbor_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.rem_mod_nonneg in * by lia.
  unfold CityNeighbor.
  repeat destruct Z.eq_dec; try congruence.
  destruct Z_lt_dec; lia.
Qed.

Lemma proof_of_city_neighbor_return_wit_3 : city_neighbor_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_city_neighbor_return_wit_3_split_goal_1.
Qed.

Lemma proof_of_city_neighbor_return_wit_4_split_goal_1 : city_neighbor_return_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.rem_mod_nonneg in * by lia.
  unfold CityNeighbor.
  repeat destruct Z.eq_dec; try congruence.
  destruct Z_lt_dec; lia.
Qed.

Lemma proof_of_city_neighbor_return_wit_4 : city_neighbor_return_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_city_neighbor_return_wit_4_split_goal_1.
Qed.

Lemma proof_of_city_neighbor_return_wit_5_split_goal_1 : city_neighbor_return_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CityNeighbor.
  repeat match goal with
  | |- context [if ?decision then _ else _] => destruct decision
  end; lia.
Qed.

Lemma proof_of_city_neighbor_return_wit_5 : city_neighbor_return_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_city_neighbor_return_wit_5_split_goal_1.
Qed.

Lemma proof_of_city_neighbor_return_wit_6_split_goal_1 : city_neighbor_return_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CityNeighbor.
  repeat match goal with
  | |- context [if ?decision then _ else _] => destruct decision
  end; lia.
Qed.

Lemma proof_of_city_neighbor_return_wit_6 : city_neighbor_return_wit_6.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_city_neighbor_return_wit_6_split_goal_1.
Qed.

Lemma proof_of_city_neighbor_return_wit_7_split_goal_1 : city_neighbor_return_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CityNeighbor.
  repeat match goal with
  | |- context [if ?decision then _ else _] => destruct decision
  end; lia.
Qed.

Lemma proof_of_city_neighbor_return_wit_7 : city_neighbor_return_wit_7.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_city_neighbor_return_wit_7_split_goal_1.
Qed.

Lemma proof_of_city_neighbor_return_wit_8_split_goal_1 : city_neighbor_return_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CityNeighbor.
  repeat match goal with
  | |- context [if ?decision then _ else _] => destruct decision
  end; lia.
Qed.

Lemma proof_of_city_neighbor_return_wit_8 : city_neighbor_return_wit_8.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_city_neighbor_return_wit_8_split_goal_1.
Qed.

Lemma proof_of_city_flood_entail_wit_1_split_goal_1 : city_flood_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
Qed.

Lemma proof_of_city_flood_entail_wit_1 : city_flood_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_city_flood_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_city_flood_entail_wit_3_split_goal_1 : city_flood_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || auto).
  unfold CitySeeded. cbn [sublist].
  split; [constructor |]. split; [intros; lia |]. split.
  - intros v Hv. assert (Hz : Znth v s 0 = 0) by (apply PreH14; lia).
    rewrite Hz. split; [auto | lia].
  - intros v Hv. assert (Hz : Znth v s 0 = 0) by (apply PreH14; lia).
    rewrite Hz. simpl. lia.
Qed.

Lemma proof_of_city_flood_entail_wit_3 : city_flood_entail_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_city_flood_entail_wit_3_split_goal_1.
Qed.

Lemma proof_of_city_flood_entail_wit_4_1_split_goal_1 : city_flood_entail_wit_4_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || auto).
  rewrite !Zlength_replace_Znth in *.
  eapply city_seeded_append__flood_seed; eauto; try lia; nia.
Qed.

Lemma proof_of_city_flood_entail_wit_4_1 : city_flood_entail_wit_4_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_city_flood_entail_wit_4_1_split_goal_1.
Qed.

Lemma proof_of_city_flood_entail_wit_4_2_split_goal_1 : city_flood_entail_wit_4_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || auto).
  destruct PreH18 as [Hnd [Hq [Hs Hmem]]].
  unfold CitySeeded. split; [exact Hnd |]. split.
  - intros i Hi. specialize (Hq i Hi). lia.
  - split; [| exact Hmem]. intros v Hv. destruct (Hs v Hv) as [Hb Heq].
    split; [exact Hb |]. rewrite Heq. split; intros [Hv' Hm]; split; auto.
    + lia.
    + destruct (Z.eq_dec v source); [subst; contradiction | lia].
Qed.

Lemma proof_of_city_flood_entail_wit_4_2 : city_flood_entail_wit_4_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_city_flood_entail_wit_4_2_split_goal_1.
Qed.

Lemma proof_of_city_flood_entail_wit_5_split_goal_1 : city_flood_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || auto).
  assert (Hsource : source = cols) by lia. subst source.
  destruct PreH17 as [Hnd [Hq [Hs Hmem]]].
  unfold CityFloodProgress. split; [exact Hnd |]. split.
  - intros i Hi. pose proof (Hq i Hi) as Hb.
    assert (Hv : 0 <= Znth i q 0 < Zlength s) by nia.
    pose proof (city_prefix_member__flood_seed q tail i ltac:(nia) Hi) as Hin.
    apply (proj2 (Hmem _ Hv)) in Hin.
    apply (proj1 (proj2 (Hs _ Hv))) in Hin.
    split; [nia |]. unfold CityWatered.
    exists (Znth i q 0). split; [exact Hb |]. split; [tauto | apply Relation_Operators.rt_refl].
  - split.
    + intros v Hv. split; [apply (proj1 (Hs v ltac:(lia))) | apply Hmem; lia].
    + split.
      * intros source_index Hs' Hmask. apply (proj2 (proj2 (Hs source_index ltac:(nia)))). auto.
      * split; [intros; lia | left; reflexivity].
Qed.

Lemma proof_of_city_flood_entail_wit_5 : city_flood_entail_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_city_flood_entail_wit_5_split_goal_1.
Qed.

Lemma proof_of_city_flood_entail_wit_6_split_goal_1 : city_flood_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (head + 1 - 1) with head by lia.
  destruct PreH18 as [Hnd [Hqueue [Hseen [Hseed [Hdone Hactive]]]]].
  unfold CityFloodProgress.
  split; [exact Hnd|].
  split; [exact Hqueue|].
  split; [exact Hseen|].
  split; [exact Hseed|].
  split; [exact Hdone|].
  right. split.
  - exact (proj1 (Hqueue head ltac:(lia))).
  - split.
    + apply city_prefix_member__flood_control; lia.
    + intros d Hd. lia.
Qed.

Lemma proof_of_city_flood_entail_wit_6_split_goal_2 : city_flood_entail_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (head + 1 - 1) with head by lia.
  destruct PreH18 as [Hnd [Hqueue Hrest]].
  pose proof (Hqueue head ltac:(lia)) as Hentry. tauto.
Qed.

Lemma proof_of_city_flood_entail_wit_6_split_goal_3 : city_flood_entail_wit_6_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (head + 1 - 1) with head by lia.
  destruct PreH18 as [Hnd [Hqueue Hrest]].
  pose proof (Hqueue head ltac:(lia)) as Hentry. tauto.
Qed.

Lemma proof_of_city_flood_entail_wit_6_split_goal_4 : city_flood_entail_wit_6_split_goal_4.
Proof. LLM_pre_process ltac:(lia || int_auto). all: replace (head + 1 - 1) with head by lia; reflexivity. Qed.

Lemma proof_of_city_flood_entail_wit_6_split_goal_5 : city_flood_entail_wit_6_split_goal_5.
Proof. LLM_pre_process ltac:(lia || int_auto). all: replace (head + 1 - 1) with head by lia; reflexivity. Qed.

Lemma proof_of_city_flood_entail_wit_6_split_goal_6 : city_flood_entail_wit_6_split_goal_6.
Proof. LLM_pre_process ltac:(lia || int_auto). all: replace (head + 1 - 1) with head by lia; reflexivity. Qed.

Lemma proof_of_city_flood_entail_wit_6_split_goal_7 : city_flood_entail_wit_6_split_goal_7.
Proof. LLM_pre_process ltac:(lia || int_auto). all: replace (head + 1 - 1) with head by lia; reflexivity. Qed.

Lemma proof_of_city_flood_entail_wit_6 : city_flood_entail_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_city_flood_entail_wit_6_split_goal_1.
  - Goal_apply proof_of_city_flood_entail_wit_6_split_goal_2.
  - Goal_apply proof_of_city_flood_entail_wit_6_split_goal_3.
  - Goal_apply proof_of_city_flood_entail_wit_6_split_goal_4.
  - Goal_apply proof_of_city_flood_entail_wit_6_split_goal_5.
  - Goal_apply proof_of_city_flood_entail_wit_6_split_goal_6.
  - Goal_apply proof_of_city_flood_entail_wit_6_split_goal_7.
Qed.

Lemma proof_of_city_flood_entail_wit_7_split_goal_1 : city_flood_entail_wit_7_split_goal_1.
Proof. LLM_pre_process ltac:(lia || int_auto). all: rewrite <- PreH8; assumption. Qed.

Lemma proof_of_city_flood_entail_wit_7_split_goal_2 : city_flood_entail_wit_7_split_goal_2.
Proof. LLM_pre_process ltac:(lia || int_auto). all: rewrite <- PreH8; assumption. Qed.

Lemma proof_of_city_flood_entail_wit_7_split_goal_3 : city_flood_entail_wit_7_split_goal_3.
Proof. LLM_pre_process ltac:(lia || int_auto). all: rewrite <- PreH8; assumption. Qed.

Lemma proof_of_city_flood_entail_wit_7_split_goal_4 : city_flood_entail_wit_7_split_goal_4.
Proof. LLM_pre_process ltac:(lia || int_auto). all: rewrite <- PreH8; assumption. Qed.

Lemma proof_of_city_flood_entail_wit_7_split_goal_5 : city_flood_entail_wit_7_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH27 as [Hnd [Hqueue [Hseen Hrest]]].
  eapply city_queue_capacity__flood_control with (q := q) (seen := s) (v := retval).
  - lia.
  - symmetry. exact PreH1.
  - exact Hnd.
  - intros i Hi. exact (proj1 (Hqueue i Hi)).
  - intros x Hx. exact (proj2 (Hseen x Hx)).
  - lia.
  - exact PreH5.
Qed.

Lemma proof_of_city_flood_entail_wit_7_split_goal_6 : city_flood_entail_wit_7_split_goal_6.
Proof. LLM_pre_process ltac:(lia || int_auto). all: exact PreH8. Qed.

Lemma proof_of_city_flood_entail_wit_7_split_goal_7 : city_flood_entail_wit_7_split_goal_7.
Proof. LLM_pre_process ltac:(lia || int_auto). all: exact PreH8. Qed.

Lemma proof_of_city_flood_entail_wit_7_split_goal_8 : city_flood_entail_wit_7_split_goal_8.
Proof. LLM_pre_process ltac:(lia || int_auto). all: exact PreH8. Qed.

Lemma proof_of_city_flood_entail_wit_7_split_goal_9 : city_flood_entail_wit_7_split_goal_9.
Proof. LLM_pre_process ltac:(lia || int_auto). all: exact PreH8. Qed.

Lemma proof_of_city_flood_entail_wit_7_split_goal_10 : city_flood_entail_wit_7_split_goal_10.
Proof. LLM_pre_process ltac:(lia || int_auto). all: exact PreH8. Qed.

Lemma proof_of_city_flood_entail_wit_7_split_goal_11 : city_flood_entail_wit_7_split_goal_11.
Proof. LLM_pre_process ltac:(lia || int_auto). all: exact PreH8. Qed.

Lemma proof_of_city_flood_entail_wit_7 : city_flood_entail_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_city_flood_entail_wit_7_split_goal_1.
  - Goal_apply proof_of_city_flood_entail_wit_7_split_goal_2.
  - Goal_apply proof_of_city_flood_entail_wit_7_split_goal_3.
  - Goal_apply proof_of_city_flood_entail_wit_7_split_goal_4.
  - Goal_apply proof_of_city_flood_entail_wit_7_split_goal_5.
  - Goal_apply proof_of_city_flood_entail_wit_7_split_goal_6.
  - Goal_apply proof_of_city_flood_entail_wit_7_split_goal_7.
  - Goal_apply proof_of_city_flood_entail_wit_7_split_goal_8.
  - Goal_apply proof_of_city_flood_entail_wit_7_split_goal_9.
  - Goal_apply proof_of_city_flood_entail_wit_7_split_goal_10.
  - Goal_apply proof_of_city_flood_entail_wit_7_split_goal_11.
Qed.

Lemma proof_of_city_flood_entail_wit_8_1_split_goal_1 : city_flood_entail_wit_8_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth in PreH3, PreH4.
  rewrite Znth_replace_Znth_Diff by lia.
  rewrite <- PreH24.
  eapply city_flood_append__flood_append; eauto; lia.
Qed.

Lemma proof_of_city_flood_entail_wit_8_1_split_goal_2 : city_flood_entail_wit_8_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth in PreH4.
  rewrite Znth_replace_Znth_Diff by lia.
  lia.
Qed.

Lemma proof_of_city_flood_entail_wit_8_1_split_goal_3 : city_flood_entail_wit_8_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth in PreH4.
  rewrite Znth_replace_Znth_Diff by lia.
  lia.
Qed.

Lemma proof_of_city_flood_entail_wit_8_1_split_goal_4 : city_flood_entail_wit_8_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth in PreH4.
  rewrite Znth_replace_Znth_Diff by lia.
  lia.
Qed.

Lemma proof_of_city_flood_entail_wit_8_1_split_goal_5 : city_flood_entail_wit_8_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth in PreH4.
  rewrite Znth_replace_Znth_Diff by lia.
  lia.
Qed.

Lemma proof_of_city_flood_entail_wit_8_1_split_goal_6 : city_flood_entail_wit_8_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth in PreH4.
  rewrite Znth_replace_Znth_Diff by lia.
  lia.
Qed.

Lemma proof_of_city_flood_entail_wit_8_1_split_goal_7 : city_flood_entail_wit_8_1_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth in PreH4.
  rewrite Znth_replace_Znth_Diff by lia.
  lia.
Qed.

Lemma proof_of_city_flood_entail_wit_8_1 : city_flood_entail_wit_8_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_city_flood_entail_wit_8_1_split_goal_1.
  - Goal_apply proof_of_city_flood_entail_wit_8_1_split_goal_2.
  - Goal_apply proof_of_city_flood_entail_wit_8_1_split_goal_3.
  - Goal_apply proof_of_city_flood_entail_wit_8_1_split_goal_4.
  - Goal_apply proof_of_city_flood_entail_wit_8_1_split_goal_5.
  - Goal_apply proof_of_city_flood_entail_wit_8_1_split_goal_6.
  - Goal_apply proof_of_city_flood_entail_wit_8_1_split_goal_7.
Qed.

Lemma proof_of_city_flood_entail_wit_8_2_split_goal_1 : city_flood_entail_wit_8_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CityFloodProgress in *.
  destruct PreH27 as [Hnodup [Hqueue [Hseen [Hseed [Hdone Hactive]]]]].
  split; [exact Hnodup|]. split; [exact Hqueue|].
  split; [exact Hseen|]. split; [exact Hseed|]. split; [exact Hdone|].
  right. destruct Hactive as [Hnone | [Hbound [Hin Hdirs]]]; [lia|].
  split; [exact Hbound|]. split; [exact Hin|].
  intros d Hd Hdown.
  destruct (Z_lt_dec d direction) as [Hold|Hnew].
  - apply Hdirs; [lia|exact Hdown].
  - assert (d = direction) by lia. subst d.
    rewrite <- PreH8.
    destruct (Hseen retval ltac:(lia)) as [[Hzero|Hone] Hmembership]; lia.
Qed.

Lemma proof_of_city_flood_entail_wit_8_2 : city_flood_entail_wit_8_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_city_flood_entail_wit_8_2_split_goal_1.
Qed.

Lemma proof_of_city_flood_entail_wit_8_3_split_goal_1 : city_flood_entail_wit_8_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CityFloodProgress in *.
  destruct PreH26 as [Hnodup [Hqueue [Hseen [Hseed [Hdone Hactive]]]]].
  split; [exact Hnodup|]. split; [exact Hqueue|].
  split; [exact Hseen|]. split; [exact Hseed|]. split; [exact Hdone|].
  right. destruct Hactive as [Hnone | [Hbound [Hin Hdirs]]]; [lia|].
  split; [exact Hbound|]. split; [exact Hin|].
  intros d Hd Hdown.
  destruct (Z_lt_dec d direction) as [Hold|Hnew].
  - apply Hdirs; [lia|exact Hdown].
  - assert (d = direction) by lia. subst d.
    unfold CityDownhill in Hdown. rewrite <- PreH7 in Hdown. lia.
Qed.

Lemma proof_of_city_flood_entail_wit_8_3 : city_flood_entail_wit_8_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_city_flood_entail_wit_8_3_split_goal_1.
Qed.

Lemma proof_of_city_flood_entail_wit_8_4_split_goal_1 : city_flood_entail_wit_8_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CityFloodProgress in *.
  destruct PreH25 as [Hnodup [Hqueue [Hseen [Hseed [Hdone Hactive]]]]].
  split; [exact Hnodup|]. split; [exact Hqueue|].
  split; [exact Hseen|]. split; [exact Hseed|]. split; [exact Hdone|].
  right. destruct Hactive as [Hnone | [Hbound [Hin Hdirs]]]; [lia|].
  split; [exact Hbound|]. split; [exact Hin|].
  intros d Hd Hdown.
  destruct (Z_lt_dec d direction) as [Hold|Hnew].
  - apply Hdirs; [lia|exact Hdown].
  - assert (d = direction) by lia. subst d.
    unfold CityDownhill in Hdown. rewrite <- PreH6 in Hdown. lia.
Qed.

Lemma proof_of_city_flood_entail_wit_8_4 : city_flood_entail_wit_8_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_city_flood_entail_wit_8_4_split_goal_1.
Qed.

Lemma proof_of_city_flood_entail_wit_9_split_goal_1 : city_flood_entail_wit_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CityFloodProgress in *.
  destruct PreH21 as [Hnodup [Hqueue [Hseen [Hseed [Hdone Hactive]]]]].
  split; [exact Hnodup|]. split; [exact Hqueue|].
  split; [exact Hseen|]. split; [exact Hseed|].
  split; [|left; reflexivity].
  intros i v Hi Hdown.
  destruct (Z_lt_dec i (head - 1)) as [Hold|Hnew].
  - eapply Hdone; eauto; lia.
  - assert (i = head - 1) by lia. subst i.
    rewrite <- PreH20 in Hdown.
    destruct Hactive as [Hnone | [Hbound [Hin Hdirs]]]; [lia|].
    destruct (city_downhill_direction__flood_direction h rows cols vertex v
      ltac:(lia) ltac:(lia) Hdown) as [d [Hd Heq]].
    rewrite Heq in *. apply Hdirs; [lia|exact Hdown].
Qed.

Lemma proof_of_city_flood_entail_wit_9 : city_flood_entail_wit_9.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_city_flood_entail_wit_9_split_goal_1.
Qed.

Lemma proof_of_city_flood_entail_wit_10_split_goal_1 : city_flood_entail_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (head = tail) by lia. subst head.
  eapply city_flood_closed__flood_result; eauto; lia.
Qed.

Lemma proof_of_city_flood_entail_wit_10 : city_flood_entail_wit_10.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_city_flood_entail_wit_10_split_goal_1.
Qed.

Lemma proof_of_city_flood_entail_wit_11_1_split_goal_1 : city_flood_entail_wit_11_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH23 as [Hpoint Hmissing].
  split; [exact Hpoint |].
  rewrite city_missing_succ__flood_result by lia.
  destruct (ClassicalDescription.excluded_middle_informative
    (CityWatered h rows cols (fun s => Znth s mask 0 <> 0)
      (rows * cols - cols + column))) as [Hw | Hnw].
  - pose proof (proj2 (proj2 (Hpoint
      (rows * cols - cols + column) ltac:(nia))) Hw) as Hs.
    rewrite <- PreH11 in Hs. lia.
  - lia.
Qed.

Lemma proof_of_city_flood_entail_wit_11_1 : city_flood_entail_wit_11_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_city_flood_entail_wit_11_1_split_goal_1.
Qed.

Lemma proof_of_city_flood_entail_wit_11_2_split_goal_1 : city_flood_entail_wit_11_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH23 as [Hpoint Hmissing].
  split; [exact Hpoint |].
  rewrite city_missing_succ__flood_result by lia.
  destruct (ClassicalDescription.excluded_middle_informative
    (CityWatered h rows cols (fun s => Znth s mask 0 <> 0)
      (rows * cols - cols + column))) as [Hw | Hnw].
  - lia.
  - destruct (Hpoint (rows * cols - cols + column) ltac:(nia))
      as [Hbin Hiff].
    assert (Znth (rows * cols - cols + column) s 0 = 1) as Hs.
    { destruct Hbin as [Hz | Ho].
      - rewrite <- PreH11 in Hz. contradiction.
      - exact Ho. }
    exfalso. apply Hnw. apply Hiff. exact Hs.
Qed.

Lemma proof_of_city_flood_entail_wit_11_2 : city_flood_entail_wit_11_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_city_flood_entail_wit_11_2_split_goal_1.
Qed.

Lemma proof_of_city_flood_return_wit_1_split_goal_1 : city_flood_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (column = cols) by lia. subst column. exact PreH22.
Qed.

Lemma proof_of_city_flood_return_wit_1 : city_flood_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_city_flood_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_city_make_buckets_entail_wit_1_split_goal_1 : city_make_buckets_entail_wit_1_split_goal_1.
Proof. LLM_pre_process ltac:(lia). Qed.

Lemma proof_of_city_make_buckets_entail_wit_1 : city_make_buckets_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_city_make_buckets_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_city_make_buckets_entail_wit_3_split_goal_1 : city_make_buckets_entail_wit_3_split_goal_1.
Proof. LLM_pre_process ltac:(lia). unfold CityBuckets. split. - intros h0 Hh0. rewrite PreH12 by lia. split; [lia|]. split; [left; reflexivity|]. intros; lia. - intros; lia. Qed.

Lemma proof_of_city_make_buckets_entail_wit_3 : city_make_buckets_entail_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_city_make_buckets_entail_wit_3_split_goal_1.
Qed.

Lemma proof_of_city_make_buckets_entail_wit_4_split_goal_1 : city_make_buckets_entail_wit_4_split_goal_1.
Proof. LLM_pre_process ltac:(lia). specialize (PreH9 vertex ltac:(lia)). lia. Qed.

Lemma proof_of_city_make_buckets_entail_wit_4_split_goal_2 : city_make_buckets_entail_wit_4_split_goal_2.
Proof. LLM_pre_process ltac:(lia). specialize (PreH9 vertex ltac:(lia)). lia. Qed.

Lemma proof_of_city_make_buckets_entail_wit_4 : city_make_buckets_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_city_make_buckets_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_city_make_buckets_entail_wit_4_split_goal_2.
Qed.

Lemma proof_of_city_make_buckets_entail_wit_5_split_goal_1 : city_make_buckets_entail_wit_5_split_goal_1.
Proof. LLM_pre_process ltac:(lia). rewrite Zlength_replace_Znth in PreH2, PreH3. eapply city_buckets_push__bucket_build; eauto; lia. Qed.

Lemma proof_of_city_make_buckets_entail_wit_5 : city_make_buckets_entail_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_city_make_buckets_entail_wit_5_split_goal_1.
Qed.

Lemma proof_of_city_make_buckets_return_wit_1_split_goal_1 : city_make_buckets_return_wit_1_split_goal_1.
Proof. LLM_pre_process ltac:(lia). assert (vertex = cells) by lia. subst vertex. assumption. Qed.

Lemma proof_of_city_make_buckets_return_wit_1 : city_make_buckets_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_city_make_buckets_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_city_cell_bounds_safety_wit_5_split_goal_1 : city_cell_bounds_safety_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Z.rem_mod_nonneg by lia.
  pose proof (Z.mod_pos_bound vertex cols ltac:(lia)).
  lia.
Qed.

Lemma proof_of_city_cell_bounds_safety_wit_5_split_goal_2 : city_cell_bounds_safety_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Z.rem_mod_nonneg by lia.
  pose proof (Z.mod_pos_bound vertex cols ltac:(lia)).
  lia.
Qed.

Lemma proof_of_city_cell_bounds_safety_wit_5 : city_cell_bounds_safety_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_city_cell_bounds_safety_wit_5_split_goal_1.
  - Goal_apply proof_of_city_cell_bounds_safety_wit_5_split_goal_2.
Qed.

Lemma proof_of_city_cell_bounds_entail_wit_1_1_split_goal_1 : city_cell_bounds_entail_wit_1_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.rem_mod_nonneg by lia.
  unfold CityBoundsPartial.
  pose proof (Z.mod_pos_bound vertex cols ltac:(lia)).
  repeat split; intros; lia.
Qed.

Lemma proof_of_city_cell_bounds_entail_wit_1_1 : city_cell_bounds_entail_wit_1_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_city_cell_bounds_entail_wit_1_1_split_goal_1.
Qed.

Lemma proof_of_city_cell_bounds_entail_wit_1_2_split_goal_1 : city_cell_bounds_entail_wit_1_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CityBoundsPartial.
  repeat split; intros; lia.
Qed.

Lemma proof_of_city_cell_bounds_entail_wit_1_2 : city_cell_bounds_entail_wit_1_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_city_cell_bounds_entail_wit_1_2_split_goal_1.
Qed.

Lemma proof_of_city_cell_bounds_entail_wit_2_1_split_goal_1 : city_cell_bounds_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CityBoundsBelow in PreH21.
  pose proof (PreH21 retval ltac:(lia) PreH6) as Hcell.
  pose proof Hcell as Hcellbounds.
  destruct Hcellbounds as [Hnlow [Hnhigh Hreach]].
  pose proof PreH24 as Hpartialbounds.
  destruct Hpartialbounds as [Hlow [Hhigh Hprocessed]].
  eapply city_partial_step__cell_widen with
    (low := low) (high := high)
    (nlow := Znth retval l0 0) (nhigh := Znth retval r0 0).
  - exact PreH24.
  - rewrite <- PreH8. exact Hcell.
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
Qed.

Lemma proof_of_city_cell_bounds_entail_wit_2_1 : city_cell_bounds_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_city_cell_bounds_entail_wit_2_1_split_goal_1.
Qed.

Lemma proof_of_city_cell_bounds_entail_wit_2_2_split_goal_1 : city_cell_bounds_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CityBoundsBelow in PreH21.
  pose proof (PreH21 retval ltac:(lia) PreH6) as Hcell.
  pose proof Hcell as Hcellbounds.
  destruct Hcellbounds as [Hnlow [Hnhigh Hreach]].
  pose proof PreH24 as Hpartialbounds.
  destruct Hpartialbounds as [Hlow [Hhigh Hprocessed]].
  eapply city_partial_step__cell_widen with
    (low := low) (high := high)
    (nlow := Znth retval l0 0) (nhigh := Znth retval r0 0).
  - exact PreH24.
  - rewrite <- PreH8. exact Hcell.
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
Qed.

Lemma proof_of_city_cell_bounds_entail_wit_2_2 : city_cell_bounds_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_city_cell_bounds_entail_wit_2_2_split_goal_1.
Qed.

Lemma proof_of_city_cell_bounds_entail_wit_2_3_split_goal_1 : city_cell_bounds_entail_wit_2_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CityBoundsBelow in PreH21.
  pose proof (PreH21 retval ltac:(lia) PreH6) as Hcell.
  pose proof Hcell as Hcellbounds.
  destruct Hcellbounds as [Hnlow [Hnhigh Hreach]].
  pose proof PreH24 as Hpartialbounds.
  destruct Hpartialbounds as [Hlow [Hhigh Hprocessed]].
  eapply city_partial_step__cell_widen with
    (low := low) (high := high)
    (nlow := Znth retval l0 0) (nhigh := Znth retval r0 0).
  - exact PreH24.
  - rewrite <- PreH8. exact Hcell.
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
Qed.

Lemma proof_of_city_cell_bounds_entail_wit_2_3 : city_cell_bounds_entail_wit_2_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_city_cell_bounds_entail_wit_2_3_split_goal_1.
Qed.

Lemma proof_of_city_cell_bounds_entail_wit_2_4_split_goal_1 : city_cell_bounds_entail_wit_2_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CityBoundsBelow in PreH21.
  pose proof (PreH21 retval ltac:(lia) PreH6) as Hcell.
  pose proof Hcell as Hcellbounds.
  destruct Hcellbounds as [Hnlow [Hnhigh Hreach]].
  pose proof PreH24 as Hpartialbounds.
  destruct Hpartialbounds as [Hlow [Hhigh Hprocessed]].
  eapply city_partial_step__cell_widen with
    (low := low) (high := high)
    (nlow := Znth retval l0 0) (nhigh := Znth retval r0 0).
  - exact PreH24.
  - rewrite <- PreH8. exact Hcell.
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
Qed.

Lemma proof_of_city_cell_bounds_entail_wit_2_4 : city_cell_bounds_entail_wit_2_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_city_cell_bounds_entail_wit_2_4_split_goal_1.
Qed.

Lemma proof_of_city_cell_bounds_entail_wit_2_5_split_goal_1 : city_cell_bounds_entail_wit_2_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CityBoundsPartial in *.
  destruct PreH22 as [Hlow [Hhigh [Hself Hpartial]]].
  split; [exact Hlow |]. split; [exact Hhigh |].
  split; [exact Hself |]. intros d b Hd Hb Hedge Hpath.
  destruct (Z_lt_ge_dec d direction) as [Hold | Hnew].
  - eapply Hpartial; eauto; lia.
  - assert (d = direction) by lia. subst d.
    unfold CityDownhill in Hedge. rewrite <- PreH6 in Hedge. lia.
Qed.

Lemma proof_of_city_cell_bounds_entail_wit_2_5 : city_cell_bounds_entail_wit_2_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_city_cell_bounds_entail_wit_2_5_split_goal_1.
Qed.

Lemma proof_of_city_cell_bounds_entail_wit_2_6_split_goal_1 : city_cell_bounds_entail_wit_2_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CityBoundsPartial in *.
  destruct PreH21 as [Hlow [Hhigh [Hself Hpartial]]].
  split; [exact Hlow |]. split; [exact Hhigh |].
  split; [exact Hself |]. intros d b Hd Hb Hedge Hpath.
  destruct (Z_lt_ge_dec d direction) as [Hold | Hnew].
  - eapply Hpartial; eauto; lia.
  - assert (d = direction) by lia. subst d.
    unfold CityDownhill in Hedge. rewrite <- PreH5 in Hedge. lia.
Qed.

Lemma proof_of_city_cell_bounds_entail_wit_2_6 : city_cell_bounds_entail_wit_2_6.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_city_cell_bounds_entail_wit_2_6_split_goal_1.
Qed.

Lemma proof_of_city_cell_bounds_return_wit_1_split_goal_1 : city_cell_bounds_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  split; apply Znth_replace_Znth_Diff; lia.
Qed.

Lemma proof_of_city_cell_bounds_return_wit_1_split_goal_2 : city_cell_bounds_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Znth_replace_Znth_Same by lia.
  apply city_partial_complete__cell_exit; try lia.
  assert (direction = 4) by lia. subst direction. exact PreH14.
Qed.

Lemma proof_of_city_cell_bounds_return_wit_1 : city_cell_bounds_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_city_cell_bounds_return_wit_1_split_goal_1.
  - Goal_apply proof_of_city_cell_bounds_return_wit_1_split_goal_2.
Qed.

Lemma proof_of_city_bounds_entail_wit_1_split_goal_1 : city_bounds_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CityBoundsBelow. intros v Hv Hnegative.
  all: match goal with
  | H : forall j : Z, _ -> 1 <= Znth j ?h 0 /\ _
    |- CityCellBounds _ _ _ ?i _ _ =>
      pose proof (H i ltac:(lia)); lia
  end.
Qed.

Lemma proof_of_city_bounds_entail_wit_1 : city_bounds_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_city_bounds_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_city_bounds_entail_wit_2_split_goal_1 : city_bounds_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : CityBuckets ?h ?b ?p ?cells ?mh ?upto |- _ =>
    destruct H as [HB HP];
    pose proof (HB level ltac:(lia)) as [[Hlo Hhi] [Hhead Hmax]]
  end.
  destruct H as [Hbounds Hcase].
  destruct Hcase as [Hlower | [Heq Hgreater]].
  - apply (PreH18 i Hbounds Hlower).
  - exfalso. specialize (Hmax i ltac:(lia) Heq). lia.
Qed.

Lemma proof_of_city_bounds_entail_wit_2_split_goal_2 : city_bounds_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : CityBuckets ?h ?b ?p ?cells ?mh ?upto |- _ =>
    destruct H as [HB HP];
    pose proof (HB level ltac:(lia)) as [[Hlo Hhi] [Hhead Hmax]]
  end.
  destruct Hhead; [lia | assumption].
Qed.

Lemma proof_of_city_bounds_entail_wit_2_split_goal_3 : city_bounds_entail_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : CityBuckets ?h ?b ?p ?cells ?mh ?upto |- _ =>
    destruct H as [HB HP];
    pose proof (HB level ltac:(lia)) as [[Hlo Hhi] [Hhead Hmax]]
  end.
  lia.
Qed.

Lemma proof_of_city_bounds_entail_wit_2_split_goal_4 : city_bounds_entail_wit_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : CityBuckets ?h ?b ?p ?cells ?mh ?upto |- _ =>
    destruct H as [HB HP];
    pose proof (HB level ltac:(lia)) as [[Hlo Hhi] [Hhead Hmax]]
  end.
  exact Hlo.
Qed.

Lemma proof_of_city_bounds_entail_wit_2 : city_bounds_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_city_bounds_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_city_bounds_entail_wit_2_split_goal_2.
  - Goal_apply proof_of_city_bounds_entail_wit_2_split_goal_3.
  - Goal_apply proof_of_city_bounds_entail_wit_2_split_goal_4.
Qed.

Lemma proof_of_city_bounds_entail_wit_3_split_goal_1 : city_bounds_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec i vertex) as [->|Hneq]; [exact PreH6|].
  destruct (PreH7 i ltac:(lia)) as [Hl Hr].
  rewrite Hl, Hr.
  apply PreH23. split; [lia|].
  destruct (Z_lt_dec (Znth i h 0) level) as [Hlower|Hnotlower].
  - left. exact Hlower.
  - right. split; [lia|].
    destruct (Z_lt_dec vertex i) as [Hlater|Hnotlater]; [exact Hlater|].
    destruct PreH21 as [_ HP].
    destruct (HP vertex ltac:(lia)) as [_ [_ Hmaximum]].
    assert (Hheight : Znth vertex h 0 = level) by (apply PreH22; lia).
    assert (Hprevious : i <= Znth vertex p 0).
    { apply Hmaximum; lia. }
    lia.
Qed.

Lemma proof_of_city_bounds_entail_wit_3_split_goal_2 : city_bounds_entail_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : CityBuckets ?h ?b ?p ?cells ?mh ?upto |- _ =>
    destruct H as [HB HP];
    pose proof (HP vertex ltac:(lia)) as [[Hlo Hhi] [Hsame Hmax]]
  end.
  destruct Hsame as [Hminus | Hsame]; [lia | ].
  rewrite Hsame. auto.
Qed.

Lemma proof_of_city_bounds_entail_wit_3_split_goal_3 : city_bounds_entail_wit_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : CityBuckets ?h ?b ?p ?cells ?mh ?upto |- _ =>
    destruct H as [HB HP];
    pose proof (HP vertex ltac:(lia)) as [[Hlo Hhi] [Hsame Hmax]]
  end.
  lia.
Qed.

Lemma proof_of_city_bounds_entail_wit_3_split_goal_4 : city_bounds_entail_wit_3_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : CityBuckets ?h ?b ?p ?cells ?mh ?upto |- _ =>
    destruct H as [HB HP];
    pose proof (HP vertex ltac:(lia)) as [[Hlo Hhi] [Hsame Hmax]]
  end.
  exact Hlo.
Qed.

Lemma proof_of_city_bounds_entail_wit_3 : city_bounds_entail_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_city_bounds_entail_wit_3_split_goal_1.
  - Goal_apply proof_of_city_bounds_entail_wit_3_split_goal_2.
  - Goal_apply proof_of_city_bounds_entail_wit_3_split_goal_3.
  - Goal_apply proof_of_city_bounds_entail_wit_3_split_goal_4.
Qed.

Lemma proof_of_city_bounds_entail_wit_4_split_goal_1 : city_bounds_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CityBoundsBelow. intros v Hv Hbelow.
  all: match goal with
  | H : forall j : Z, _ -> CityCellBounds _ _ _ j _ _
    |- CityCellBounds _ _ _ ?i _ _ =>
      apply H; intuition lia
  end.
Qed.

Lemma proof_of_city_bounds_entail_wit_4 : city_bounds_entail_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_city_bounds_entail_wit_4_split_goal_1.
Qed.

Lemma proof_of_city_bounds_return_wit_1_split_goal_1 : city_bounds_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CityBoundsTable. intros v Hv.
  apply (PreH13 v Hv).
  pose proof (PreH9 v Hv). lia.
Qed.

Lemma proof_of_city_bounds_return_wit_1 : city_bounds_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_city_bounds_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_city_bounds_partial_solve_wit_3_pure_split_goal_1 : city_bounds_partial_solve_wit_3_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial; unfold CityBoundsBelow; intros i Hi Hheight.
  all: match goal with
  | H : forall j : Z, _ -> CityCellBounds _ _ _ j _ _
    |- CityCellBounds _ _ _ ?i _ _ =>
      apply H; intuition lia
  end.
Qed.

Lemma proof_of_city_bounds_partial_solve_wit_3_pure : city_bounds_partial_solve_wit_3_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_city_bounds_partial_solve_wit_3_pure_split_goal_1.
Qed.

Lemma proof_of_city_interval_cover_entail_wit_1_split_goal_1 : city_interval_cover_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply city_greedy_init__greedy_frontier; eauto.
Qed.

Lemma proof_of_city_interval_cover_entail_wit_1 : city_interval_cover_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_city_interval_cover_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_city_interval_cover_entail_wit_2_split_goal_1 : city_interval_cover_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_city_interval_cover_entail_wit_2 : city_interval_cover_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_city_interval_cover_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_city_interval_cover_entail_wit_3_1_split_goal_1 : city_interval_cover_entail_wit_3_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z_lt_dec i source).
  - pose proof (PreH24 i ltac:(lia)). lia.
  - assert (i = source) by lia. subst i. lia.
Qed.

Lemma proof_of_city_interval_cover_entail_wit_3_1_split_goal_2 : city_interval_cover_entail_wit_3_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH11 source ltac:(lia)) as Hbounds. lia.
Qed.

Lemma proof_of_city_interval_cover_entail_wit_3_1 : city_interval_cover_entail_wit_3_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_city_interval_cover_entail_wit_3_1_split_goal_1.
  - Goal_apply proof_of_city_interval_cover_entail_wit_3_1_split_goal_2.
Qed.

Lemma proof_of_city_interval_cover_entail_wit_4_split_goal_1 : city_interval_cover_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply city_greedy_step__greedy_frontier; try eassumption.
  - rewrite <- Zlength_replace_Znth with (n:=best_source) (v:=1). exact PreH3.
  - lia.
  - lia.
  - lia.
  - intros s Hs Hl. apply PreH22. split; [lia|exact Hl].
  - intro Hp. specialize (PreH21 ltac:(lia)). tauto.
Qed.

Lemma proof_of_city_interval_cover_entail_wit_4_split_goal_2 : city_interval_cover_entail_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (covered < best).
  { eapply (city_scan_progress__greedy_frontier l r cols covered best); [lia|eassumption|].
    intros s Hs Hl. apply PreH22. split; [lia|exact Hl]. }
  lia.
Qed.

Lemma proof_of_city_interval_cover_entail_wit_4 : city_interval_cover_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_city_interval_cover_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_city_interval_cover_entail_wit_4_split_goal_2.
Qed.

Lemma proof_of_city_interval_cover_return_wit_1_split_goal_1 : city_interval_cover_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (covered = cols) by lia. subst covered.
  eapply city_greedy_finish__greedy_frontier; eauto.
Qed.

Lemma proof_of_city_interval_cover_return_wit_1_split_goal_2 : city_interval_cover_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply (city_greedy_positive__greedy_frontier l r mask cols covered factories); eauto; lia.
Qed.

Lemma proof_of_city_interval_cover_return_wit_1 : city_interval_cover_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_city_interval_cover_return_wit_1_split_goal_1.
  - Goal_apply proof_of_city_interval_cover_return_wit_1_split_goal_2.
Qed.

Lemma proof_of_city_count_selected_safety_wit_3_split_goal_1 : city_count_selected_safety_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  all: specialize (PreH9 source ltac:(lia)); dump_pre_spatial; lia.
Qed.

Lemma proof_of_city_count_selected_safety_wit_3_split_goal_2 : city_count_selected_safety_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  all: specialize (PreH9 source ltac:(lia)); dump_pre_spatial; lia.
Qed.

Lemma proof_of_city_count_selected_safety_wit_3 : city_count_selected_safety_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_city_count_selected_safety_wit_3_split_goal_1.
  - Goal_apply proof_of_city_count_selected_safety_wit_3_split_goal_2.
Qed.

Lemma proof_of_city_count_selected_entail_wit_1_split_goal_1 : city_count_selected_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  all: unfold sublist, sum; simpl; lia.
Qed.

Lemma proof_of_city_count_selected_entail_wit_1_split_goal_2 : city_count_selected_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  all: unfold sublist, sum; simpl; lia.
Qed.

Lemma proof_of_city_count_selected_entail_wit_1_split_goal_3 : city_count_selected_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  all: unfold sublist, sum; simpl; lia.
Qed.

Lemma proof_of_city_count_selected_entail_wit_1_split_goal_4 : city_count_selected_entail_wit_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  all: unfold sublist, sum; simpl; lia.
Qed.

Lemma proof_of_city_count_selected_entail_wit_1_split_goal_5 : city_count_selected_entail_wit_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia).
  all: unfold sublist, sum; simpl; lia.
Qed.

Lemma proof_of_city_count_selected_entail_wit_1 : city_count_selected_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_city_count_selected_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_city_count_selected_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_city_count_selected_entail_wit_1_split_goal_3.
  - Goal_apply proof_of_city_count_selected_entail_wit_1_split_goal_4.
  - Goal_apply proof_of_city_count_selected_entail_wit_1_split_goal_5.
Qed.

Lemma proof_of_city_count_selected_entail_wit_2_split_goal_1 : city_count_selected_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  all: rewrite city_prefix_sum_succ__selection_count by lia; specialize (PreH10 source ltac:(lia)); lia.
Qed.

Lemma proof_of_city_count_selected_entail_wit_2_split_goal_2 : city_count_selected_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  all: rewrite city_prefix_sum_succ__selection_count by lia; specialize (PreH10 source ltac:(lia)); lia.
Qed.

Lemma proof_of_city_count_selected_entail_wit_2_split_goal_3 : city_count_selected_entail_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  all: rewrite city_prefix_sum_succ__selection_count by lia; specialize (PreH10 source ltac:(lia)); lia.
Qed.

Lemma proof_of_city_count_selected_entail_wit_2_split_goal_4 : city_count_selected_entail_wit_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  all: rewrite city_prefix_sum_succ__selection_count by lia; specialize (PreH10 source ltac:(lia)); lia.
Qed.

Lemma proof_of_city_count_selected_entail_wit_2_split_goal_5 : city_count_selected_entail_wit_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia).
  all: rewrite city_prefix_sum_succ__selection_count by lia; specialize (PreH10 source ltac:(lia)); lia.
Qed.

Lemma proof_of_city_count_selected_entail_wit_2 : city_count_selected_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_city_count_selected_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_city_count_selected_entail_wit_2_split_goal_2.
  - Goal_apply proof_of_city_count_selected_entail_wit_2_split_goal_3.
  - Goal_apply proof_of_city_count_selected_entail_wit_2_split_goal_4.
  - Goal_apply proof_of_city_count_selected_entail_wit_2_split_goal_5.
Qed.

Lemma proof_of_city_count_selected_return_wit_1_split_goal_1 : city_count_selected_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  all: replace source with (Zlength mask) in PreH9 by lia; unfold sublist in PreH9; rewrite Zlength_correct, Nat2Z.id in PreH9; simpl in PreH9; rewrite firstn_all in PreH9; exact PreH9.
Qed.

Lemma proof_of_city_count_selected_return_wit_1 : city_count_selected_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_city_count_selected_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_city_next_selection_entail_wit_1_split_goal_1 : city_next_selection_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: intros; reflexivity.
Qed.

Lemma proof_of_city_next_selection_entail_wit_1_split_goal_2 : city_next_selection_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: intros; lia.
Qed.

Lemma proof_of_city_next_selection_entail_wit_1 : city_next_selection_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_city_next_selection_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_city_next_selection_entail_wit_1_split_goal_2.
Qed.

Lemma proof_of_city_next_selection_return_wit_1_split_goal_1 : city_next_selection_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply city_rank_carry__mask_rank; eauto.
  rewrite Zlength_replace_Znth in PreH1. exact PreH1.
Qed.

Lemma proof_of_city_next_selection_return_wit_1_split_goal_2 : city_next_selection_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth in PreH1.
  destruct (Z.eq_dec position i) as [Heq | Hneq].
  - subst i. rewrite Znth_replace_Znth_Same by lia. auto.
  - rewrite Znth_replace_Znth_Diff by lia. apply PreH10. lia.
Qed.

Lemma proof_of_city_next_selection_return_wit_1 : city_next_selection_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_city_next_selection_return_wit_1_split_goal_1.
  - Goal_apply proof_of_city_next_selection_return_wit_1_split_goal_2.
Qed.

Lemma proof_of_city_next_selection_return_wit_2_split_goal_1 : city_next_selection_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply city_rank_zero__mask_rank; eauto.
  intros i Hi. destruct (PreH10 i ltac:(lia)) as [_ Hz]. exact Hz.
Qed.

Lemma proof_of_city_next_selection_return_wit_2_split_goal_2 : city_next_selection_return_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply city_rank_ones__mask_rank; eauto; try lia.
  intros i Hi. destruct (PreH10 i ltac:(lia)) as [Ho _]. exact Ho.
Qed.

Lemma proof_of_city_next_selection_return_wit_2 : city_next_selection_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_city_next_selection_return_wit_2_split_goal_1.
  - Goal_apply proof_of_city_next_selection_return_wit_2_split_goal_2.
Qed.

Lemma proof_of_city_exhaustive_entail_wit_1 : city_exhaustive_entail_wit_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 prop_apply_p (IntArray.full_Zlength selected cols mask). Intros_p Hlen.
 assert (Hinitial:CityEnumerationBest h mask rows cols cols).
 { apply city_enumeration_initial__enumeration_step; auto; lia. }
 Right. Exists cols 1 mask s0 q0.
 split_pure_spatial.
 - repeat progress cancel.
 - split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_city_exhaustive_entail_wit_2_1 : city_exhaustive_entail_wit_2_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 prop_apply_p (IntArray.full_Zlength selected cols mask_2). Intros_p Hlen.
 assert (Hold:CityEnumerationBest h mask rows cols best) by auto.
 destruct Hold as (Holen & Hobin & Hatt & Hprev).
 assert (Hnbin:Forall (fun x=>x=0 \/ x=1) mask_2).
 { apply city_binary_point__enumeration_step. intros; apply PreH1; lia. }
 assert (Hfeas:CityMaskFeasible h mask rows cols).
 { apply (proj1 (city_mask_nonzero_feasible__enumeration_step h mask rows cols Holen Hobin)).
   apply city_missing_feasible__enumeration_step. destruct PreH7 as [_ Hmissing]. lia. }
 assert (Hpositive:1<=retval).
 { pose proof (city_count_positive__enumeration_step h mask rows cols ltac:(lia) Holen Hobin Hfeas). lia. }
 assert (Hnext:CityEnumerationBest h mask_2 rows cols retval).
 { eapply city_enumeration_advance__enumeration_step with (old:=mask) (best:=best); eauto; try lia.
   - exists (fun s=>Znth s mask 0=1). split; [exact Hfeas|].
     rewrite city_count_mask__enumeration_step by auto. lia. }
 Right. Exists retval retval_3 mask_2 s q.
 split_pure_spatial.
 - repeat progress cancel.
 - split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_city_exhaustive_entail_wit_2_2 : city_exhaustive_entail_wit_2_2.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 pose proof (PreH23 PreH21) as Henum.
 destruct Henum as [Hlen [Hbin Hrest]].
 pose proof (city_rank_bound__enumeration_end mask Hbin) as [_ Hmax].
 rewrite Hlen in Hmax. unfold CityMaskLimit in PreH3.
 specialize (Hmax PreH3). lia.
Qed.

Lemma proof_of_city_exhaustive_entail_wit_2_3 : city_exhaustive_entail_wit_2_3.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 prop_apply_p (IntArray.full_Zlength selected cols mask_2). Intros_p Hlen.
 assert (Hold:CityEnumerationBest h mask rows cols best) by auto.
 assert (Hnbin:Forall (fun x=>x=0 \/ x=1) mask_2).
 { apply city_binary_point__enumeration_step. intros; apply PreH1; lia. }
 assert (Hnext:CityEnumerationBest h mask_2 rows cols best).
 { eapply city_enumeration_advance__enumeration_step with (old:=mask) (best:=best); eauto; try lia.
   - destruct Hold as (_ & _ & Hatt & _). exact Hatt.
   - intros Hfeas. exfalso. apply PreH4.
     destruct Hold as (Holen & Hobin & _).
     assert (Hnz:CityFeasible h rows cols (fun s=>Znth s mask 0<>0)).
     { apply (proj2 (city_mask_nonzero_feasible__enumeration_step h mask rows cols Holen Hobin)). exact Hfeas. }
     apply city_missing_feasible__enumeration_step in Hnz.
     destruct PreH7 as [_ Hmissing]. lia. }
 Right. Exists best retval_3 mask_2 s q.
 split_pure_spatial.
 - repeat progress cancel.
 - split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_city_exhaustive_entail_wit_2_4 : city_exhaustive_entail_wit_2_4.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 pose proof (city_enumeration_finish__enumeration_end h mask rows cols best
   (PreH23 PreH21) PreH3 PreH20) as Hminimum.
 Left. Exists best retval_3 mask_2 s q.
 split_pure_spatial.
 - repeat progress cancel.
 - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_city_exhaustive_entail_wit_2_5 : city_exhaustive_entail_wit_2_5.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 prop_apply_p (IntArray.full_Zlength selected cols mask_2). Intros_p Hlen.
 assert (Hold:CityEnumerationBest h mask rows cols best) by auto.
 assert (Hnbin:Forall (fun x=>x=0 \/ x=1) mask_2).
 { apply city_binary_point__enumeration_step. intros; apply PreH1; lia. }
 assert (Hnext:CityEnumerationBest h mask_2 rows cols best).
 { eapply city_enumeration_advance__enumeration_step with (old:=mask) (best:=best); eauto; try lia.
   - destruct Hold as (_ & _ & Hatt & _). exact Hatt. }
 Right. Exists best retval_2 mask_2 s q.
 split_pure_spatial.
 - repeat progress cancel.
 - split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_city_exhaustive_entail_wit_2_6 : city_exhaustive_entail_wit_2_6.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 pose proof (city_enumeration_finish__enumeration_end h mask rows cols best
   (PreH19 PreH17) PreH3 PreH16) as Hminimum.
 Left. Exists best retval_2 mask_2 s q.
 split_pure_spatial.
 - repeat progress cancel.
 - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_water_to_city_return_wit_1_split_goal_1 : water_to_city_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold WaterCitySpec. right. split.
  - destruct PreH23 as [_ Hmissing].
    rewrite (city_all_mask_missing__final_routes h mask rows cols PreH24) in Hmissing.
    unfold CityAllMissing in Hmissing. lia.
  - exact PreH11.
Qed.

Lemma proof_of_water_to_city_return_wit_1 : water_to_city_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_water_to_city_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_water_to_city_return_wit_2_split_goal_1 : water_to_city_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CityBoundsTable in PreH16.
  eapply city_certified_minimum__certified_minimum; eauto.
  subst retval_3. exact PreH12.
Qed.

Lemma proof_of_water_to_city_return_wit_2 : water_to_city_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_water_to_city_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_water_to_city_return_wit_3_split_goal_1 : water_to_city_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH12 as [_ Hmissing].
  rewrite (city_all_mask_missing__final_routes h mask rows cols PreH13) in Hmissing.
  unfold CityAllMissing in Hmissing.
  unfold WaterCitySpec. left. split; lia.
Qed.

Lemma proof_of_water_to_city_return_wit_3 : water_to_city_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_water_to_city_return_wit_3_split_goal_1.
Qed.

Lemma proof_of_water_to_city_partial_solve_wit_2_pure_split_goal_1 : water_to_city_partial_solve_wit_2_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_water_to_city_partial_solve_wit_2_pure : water_to_city_partial_solve_wit_2_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_water_to_city_partial_solve_wit_2_pure_split_goal_1.
Qed.

Lemma proof_of_water_to_city_partial_solve_wit_4_pure_split_goal_1 : water_to_city_partial_solve_wit_4_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial. intros i Hi.
  assert (Hgrid : 0 <= i < rows * cols) by nia.
  unfold CityBoundsTable in PreH11.
  destruct (PreH11 i Hgrid) as [Hl [Hr Hcover]]. tauto.
Qed.

Lemma proof_of_water_to_city_partial_solve_wit_4_pure_split_goal_2 : water_to_city_partial_solve_wit_4_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  apply (city_interval_available__call_preconditions h mask s l r
    rows cols retval).
  - exact PreH17.
  - exact PreH19.
  - lia.
  - exact PreH15.
  - exact PreH11.
Qed.

Lemma proof_of_water_to_city_partial_solve_wit_4_pure : water_to_city_partial_solve_wit_4_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_water_to_city_partial_solve_wit_4_pure_split_goal_1.
  - Goal_apply proof_of_water_to_city_partial_solve_wit_4_pure_split_goal_2.
Qed.

Lemma proof_of_water_to_city_partial_solve_wit_5_pure_split_goal_1 : water_to_city_partial_solve_wit_5_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength selected cols mask_2).
  Intros_p Hlength.
  dump_pre_spatial. intros i Hi.
  destruct PreH15 as [Hbinary Hsolution].
  eapply ZRange.Forall_Znth_Zlength; [exact Hbinary | lia].
Qed.

Lemma proof_of_water_to_city_partial_solve_wit_5_pure : water_to_city_partial_solve_wit_5_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_water_to_city_partial_solve_wit_5_pure_split_goal_1.
Qed.

Lemma proof_of_water_to_city_partial_solve_wit_6_pure_split_goal_1 : water_to_city_partial_solve_wit_6_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  destruct PreH24 as [_ Hmissing].
  rewrite (city_all_mask_missing__final_routes h mask rows cols PreH25) in Hmissing.
  lia.
Qed.

Lemma proof_of_water_to_city_partial_solve_wit_6_pure : water_to_city_partial_solve_wit_6_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_water_to_city_partial_solve_wit_6_pure_split_goal_1.
Qed.

Lemma proof_of_city_fill_selection_entail_wit_2_split_goal_1 : city_fill_selection_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth in PreH1.
  destruct (Z.eq_dec i source) as [->|Hi].
  - rewrite Znth_replace_Znth_Same by lia. reflexivity.
  - rewrite Znth_replace_Znth_Diff by lia. apply PreH9. lia.
Qed.

Lemma proof_of_city_fill_selection_entail_wit_2 : city_fill_selection_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_city_fill_selection_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_city_flood_entail_wit_2_split_goal_1 : city_flood_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth in PreH4.
  destruct (Z.eq_dec i vertex) as [->|Hi].
  - rewrite Znth_replace_Znth_Same by lia. reflexivity.
  - rewrite Znth_replace_Znth_Diff by lia. apply PreH14. lia.
Qed.

Lemma proof_of_city_flood_entail_wit_2 : city_flood_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_city_flood_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_city_make_buckets_entail_wit_2_split_goal_1 : city_make_buckets_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth in PreH3.
  destruct (Z.eq_dec i level) as [->|Hi].
  - rewrite Znth_replace_Znth_Same by lia. reflexivity.
  - rewrite Znth_replace_Znth_Diff by lia. apply PreH12. lia.
Qed.

Lemma proof_of_city_make_buckets_entail_wit_2 : city_make_buckets_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_city_make_buckets_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_city_next_selection_entail_wit_2_split_goal_1 : city_next_selection_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth in PreH1.
  rewrite Znth_replace_Znth_Diff by lia. apply PreH11. lia.
Qed.

Lemma proof_of_city_next_selection_entail_wit_2_split_goal_2 : city_next_selection_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth in PreH1.
  destruct (Z.eq_dec i position) as [->|Hi].
  - rewrite Znth_replace_Znth_Same by lia.
    specialize (PreH9 position ltac:(lia)).
    specialize (PreH11 position ltac:(lia)). split; lia.
  - rewrite Znth_replace_Znth_Diff by lia. apply PreH10. lia.
Qed.

Lemma proof_of_city_next_selection_entail_wit_2_split_goal_3 : city_next_selection_entail_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth in PreH1.
  destruct (Z.eq_dec i position) as [->|Hi].
  - rewrite Znth_replace_Znth_Same by lia. left. reflexivity.
  - rewrite Znth_replace_Znth_Diff by lia. apply PreH9. lia.
Qed.

Lemma proof_of_city_next_selection_entail_wit_2 : city_next_selection_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_city_next_selection_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_city_next_selection_entail_wit_2_split_goal_2.
  - Goal_apply proof_of_city_next_selection_entail_wit_2_split_goal_3.
Qed.
