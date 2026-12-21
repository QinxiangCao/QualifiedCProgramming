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
From SimpleC.EE.LLM_bench.NOIP.y2012.P1076 Require Import treasure_hunt_goal.
From SimpleC.EE.LLM_bench.NOIP.y2012.P1076 Require Import treasure_hunt_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2012.P1076.treasure_hunt_lib.
Local Open Scope sac.

Lemma proof_of_treasure_hunt_safety_wit_3_split_goal_1 : treasure_hunt_safety_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: unfold TreasureBuilding in *.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: subst; nia.
Qed.

Lemma proof_of_treasure_hunt_safety_wit_3_split_goal_2 : treasure_hunt_safety_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: unfold TreasureBuilding in *.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: subst; nia.
Qed.

Lemma proof_of_treasure_hunt_safety_wit_3 : treasure_hunt_safety_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_treasure_hunt_safety_wit_3_split_goal_1.
  - Goal_apply proof_of_treasure_hunt_safety_wit_3_split_goal_2.
Qed.

Lemma proof_of_treasure_hunt_safety_wit_6_split_goal_1 : treasure_hunt_safety_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold TreasureBuilding in PreH17.
  destruct PreH17 as [Hn0 [Hn1 [Hm0 [Hm1 [Hstairs Hrest]]]]].
  pose proof (Hstairs floor j ltac:(lia)) as Hentry.
  replace (base + j - base) with j by lia.
  int_auto.
Qed.

Lemma proof_of_treasure_hunt_safety_wit_6_split_goal_2 : treasure_hunt_safety_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold TreasureBuilding in PreH17.
  destruct PreH17 as [Hn0 [Hn1 [Hm0 [Hm1 [Hstairs Hrest]]]]].
  pose proof (Hstairs floor j ltac:(lia)) as Hentry.
  replace (base + j - base) with j by lia.
  int_auto.
Qed.

Lemma proof_of_treasure_hunt_safety_wit_6 : treasure_hunt_safety_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_treasure_hunt_safety_wit_6_split_goal_1.
  - Goal_apply proof_of_treasure_hunt_safety_wit_6_split_goal_2.
Qed.

Lemma proof_of_treasure_hunt_safety_wit_7_split_goal_1 : treasure_hunt_safety_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: unfold TreasureBuilding in *.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: subst; nia.
Qed.

Lemma proof_of_treasure_hunt_safety_wit_7_split_goal_2 : treasure_hunt_safety_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: unfold TreasureBuilding in *.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: subst; nia.
Qed.

Lemma proof_of_treasure_hunt_safety_wit_7 : treasure_hunt_safety_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_treasure_hunt_safety_wit_7_split_goal_1.
  - Goal_apply proof_of_treasure_hunt_safety_wit_7_split_goal_2.
Qed.

Lemma proof_of_treasure_hunt_safety_wit_10_split_goal_1 : treasure_hunt_safety_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: unfold TreasureBuilding in *.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: subst; nia.
Qed.

Lemma proof_of_treasure_hunt_safety_wit_10_split_goal_2 : treasure_hunt_safety_wit_10_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: unfold TreasureBuilding in *.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: subst; nia.
Qed.

Lemma proof_of_treasure_hunt_safety_wit_10 : treasure_hunt_safety_wit_10.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_treasure_hunt_safety_wit_10_split_goal_1.
  - Goal_apply proof_of_treasure_hunt_safety_wit_10_split_goal_2.
Qed.

Lemma proof_of_treasure_hunt_safety_wit_12_split_goal_1 : treasure_hunt_safety_wit_12_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with H : TreasureBuilding _ _ _ _ |- _ => pose proof H as Hbuilding end.
  destruct Hbuilding as [Hn1 [Hnmax [Hm1 [Hmmax [Hstairs [Hsigns Hrows]]]]]].
  replace (base + pos - base) with pos by lia.
  pose proof (Hsigns floor pos ltac:(lia)) as Hsign.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_treasure_hunt_safety_wit_12_split_goal_2 : treasure_hunt_safety_wit_12_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with H : TreasureBuilding _ _ _ _ |- _ => pose proof H as Hbuilding end.
  destruct Hbuilding as [Hn1 [Hnmax [Hm1 [Hmmax [Hstairs [Hsigns Hrows]]]]]].
  replace (base + pos - base) with pos by lia.
  pose proof (Hsigns floor pos ltac:(lia)) as Hsign.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_treasure_hunt_safety_wit_12 : treasure_hunt_safety_wit_12.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_treasure_hunt_safety_wit_12_split_goal_1.
  - Goal_apply proof_of_treasure_hunt_safety_wit_12_split_goal_2.
Qed.

Lemma proof_of_treasure_hunt_safety_wit_14_split_goal_1 : treasure_hunt_safety_wit_14_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with H : TreasureBuilding _ _ _ _ |- _ => pose proof H as Hbuilding end.
  destruct Hbuilding as [Hn1 [Hnmax [Hm1 [Hmmax [Hstairs [Hsigns Hrows]]]]]].
  prop_apply_p (IntArray.seg_Zlength stairs base (base + m) (Znth floor ss nil)).
  Intros_p Hlen.
  assert (Hj : j = m) by lia.
  rewrite Hj, sublist_self in PreH15 by lia.
  pose proof (Hrows floor ltac:(lia)) as Hpositive.
  pose proof (Z.rem_bound_pos (Znth (base + pos - base) (Znth floor xs nil) 0 - 1) count ltac:(pose proof (Hsigns floor pos ltac:(lia)); replace (base+pos-base) with pos by lia; lia) ltac:(lia)) as Hmod.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_treasure_hunt_safety_wit_14_split_goal_2 : treasure_hunt_safety_wit_14_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with H : TreasureBuilding _ _ _ _ |- _ => pose proof H as Hbuilding end.
  destruct Hbuilding as [Hn1 [Hnmax [Hm1 [Hmmax [Hstairs [Hsigns Hrows]]]]]].
  prop_apply_p (IntArray.seg_Zlength stairs base (base + m) (Znth floor ss nil)).
  Intros_p Hlen.
  assert (Hj : j = m) by lia.
  rewrite Hj, sublist_self in PreH15 by lia.
  pose proof (Hrows floor ltac:(lia)) as Hpositive.
  pose proof (Z.rem_bound_pos (Znth (base + pos - base) (Znth floor xs nil) 0 - 1) count ltac:(pose proof (Hsigns floor pos ltac:(lia)); replace (base+pos-base) with pos by lia; lia) ltac:(lia)) as Hmod.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_treasure_hunt_safety_wit_14 : treasure_hunt_safety_wit_14.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_treasure_hunt_safety_wit_14_split_goal_1.
  - Goal_apply proof_of_treasure_hunt_safety_wit_14_split_goal_2.
Qed.

Lemma proof_of_treasure_hunt_safety_wit_15_split_goal_1 : treasure_hunt_safety_wit_15_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_treasure_hunt_safety_wit_15_split_goal_2 : treasure_hunt_safety_wit_15_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with H : TreasureBuilding _ _ _ _ |- _ => pose proof H as Hbuilding end.
  destruct Hbuilding as [Hn1 [Hnmax [Hm1 [Hmmax [Hstairs [Hsigns Hrows]]]]]].
  prop_apply_p (IntArray.seg_Zlength stairs base (base + m) (Znth floor ss nil)).
  Intros_p Hlen.
  assert (Hj : j = m) by lia.
  rewrite Hj, sublist_self in PreH15 by lia.
  pose proof (Hrows floor ltac:(lia)) as Hpositive.

  dump_pre_spatial. lia.
Qed.

Lemma proof_of_treasure_hunt_safety_wit_15 : treasure_hunt_safety_wit_15.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_treasure_hunt_safety_wit_15_split_goal_1.
  - Goal_apply proof_of_treasure_hunt_safety_wit_15_split_goal_2.
Qed.

Lemma proof_of_treasure_hunt_safety_wit_16_split_goal_1 : treasure_hunt_safety_wit_16_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with H : TreasureBuilding _ _ _ _ |- _ => pose proof H as Hbuilding end.
  destruct Hbuilding as [Hn1 [Hnmax [Hm1 [Hmmax [Hstairs [Hsigns Hrows]]]]]].
  replace (base + pos - base) with pos by lia.
  pose proof (Hsigns floor pos ltac:(lia)) as Hsign.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_treasure_hunt_safety_wit_16_split_goal_2 : treasure_hunt_safety_wit_16_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with H : TreasureBuilding _ _ _ _ |- _ => pose proof H as Hbuilding end.
  destruct Hbuilding as [Hn1 [Hnmax [Hm1 [Hmmax [Hstairs [Hsigns Hrows]]]]]].
  replace (base + pos - base) with pos by lia.
  pose proof (Hsigns floor pos ltac:(lia)) as Hsign.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_treasure_hunt_safety_wit_16 : treasure_hunt_safety_wit_16.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_treasure_hunt_safety_wit_16_split_goal_1.
  - Goal_apply proof_of_treasure_hunt_safety_wit_16_split_goal_2.
Qed.

Lemma proof_of_treasure_hunt_safety_wit_22_split_goal_1 : treasure_hunt_safety_wit_22_split_goal_1.
Proof.
  LLM_pre_process ltac:(unfold TreasureBuilding in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    nia).
Qed.

Lemma proof_of_treasure_hunt_safety_wit_22_split_goal_2 : treasure_hunt_safety_wit_22_split_goal_2.
Proof.
  LLM_pre_process ltac:(unfold TreasureBuilding in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    nia).
Qed.

Lemma proof_of_treasure_hunt_safety_wit_22 : treasure_hunt_safety_wit_22.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_treasure_hunt_safety_wit_22_split_goal_1.
  - Goal_apply proof_of_treasure_hunt_safety_wit_22_split_goal_2.
Qed.

Lemma proof_of_treasure_hunt_safety_wit_23_split_goal_1 : treasure_hunt_safety_wit_23_split_goal_1.
Proof.
  LLM_pre_process ltac:(unfold TreasureBuilding in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    nia).
Qed.

Lemma proof_of_treasure_hunt_safety_wit_23_split_goal_2 : treasure_hunt_safety_wit_23_split_goal_2.
Proof.
  LLM_pre_process ltac:(unfold TreasureBuilding in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    nia).
Qed.

Lemma proof_of_treasure_hunt_safety_wit_23 : treasure_hunt_safety_wit_23.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_treasure_hunt_safety_wit_23_split_goal_1.
  - Goal_apply proof_of_treasure_hunt_safety_wit_23_split_goal_2.
Qed.

Lemma proof_of_treasure_hunt_safety_wit_27_split_goal_1 : treasure_hunt_safety_wit_27_split_goal_1.
Proof.
  LLM_pre_process ltac:(unfold TreasureBuilding in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    nia).
Qed.

Lemma proof_of_treasure_hunt_safety_wit_27_split_goal_2 : treasure_hunt_safety_wit_27_split_goal_2.
Proof.
  LLM_pre_process ltac:(unfold TreasureBuilding in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    nia).
Qed.

Lemma proof_of_treasure_hunt_safety_wit_27 : treasure_hunt_safety_wit_27.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_treasure_hunt_safety_wit_27_split_goal_1.
  - Goal_apply proof_of_treasure_hunt_safety_wit_27_split_goal_2.
Qed.

Lemma proof_of_treasure_hunt_safety_wit_29_split_goal_1 : treasure_hunt_safety_wit_29_split_goal_1.
Proof.
  LLM_pre_process ltac:(unfold TreasureBuilding in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    nia).
Qed.

Lemma proof_of_treasure_hunt_safety_wit_29_split_goal_2 : treasure_hunt_safety_wit_29_split_goal_2.
Proof.
  LLM_pre_process ltac:(unfold TreasureBuilding in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    nia).
Qed.

Lemma proof_of_treasure_hunt_safety_wit_29 : treasure_hunt_safety_wit_29.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_treasure_hunt_safety_wit_29_split_goal_1.
  - Goal_apply proof_of_treasure_hunt_safety_wit_29_split_goal_2.
Qed.

Lemma proof_of_treasure_hunt_safety_wit_32_split_goal_1 : treasure_hunt_safety_wit_32_split_goal_1.
Proof.
  LLM_pre_process ltac:(unfold TreasureBuilding in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    nia).
Qed.

Lemma proof_of_treasure_hunt_safety_wit_32_split_goal_2 : treasure_hunt_safety_wit_32_split_goal_2.
Proof.
  LLM_pre_process ltac:(unfold TreasureBuilding in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    nia).
Qed.

Lemma proof_of_treasure_hunt_safety_wit_32 : treasure_hunt_safety_wit_32.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_treasure_hunt_safety_wit_32_split_goal_1.
  - Goal_apply proof_of_treasure_hunt_safety_wit_32_split_goal_2.
Qed.

Lemma proof_of_treasure_hunt_safety_wit_33_split_goal_1 : treasure_hunt_safety_wit_33_split_goal_1.
Proof.
  LLM_pre_process ltac:(unfold TreasureBuilding in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    nia).
Qed.

Lemma proof_of_treasure_hunt_safety_wit_33_split_goal_2 : treasure_hunt_safety_wit_33_split_goal_2.
Proof.
  LLM_pre_process ltac:(unfold TreasureBuilding in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    nia).
Qed.

Lemma proof_of_treasure_hunt_safety_wit_33 : treasure_hunt_safety_wit_33.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_treasure_hunt_safety_wit_33_split_goal_1.
  - Goal_apply proof_of_treasure_hunt_safety_wit_33_split_goal_2.
Qed.

Lemma proof_of_treasure_hunt_entail_wit_1_split_goal_1 : treasure_hunt_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TreasureJourney.
  exists (start :: nil).
  split; [reflexivity|].
  split; [reflexivity|].
  split; [reflexivity|].
  split.
  - intros i Hi. assert (i = 0) by lia. subst i.
    change (0 <= start < m). lia.
  - split.
    + intros i Hi. lia.
    + rewrite SumLib.ZRange.sum_Z_range_empty by lia. reflexivity.
Qed.

Lemma proof_of_treasure_hunt_entail_wit_1_split_goal_2 : treasure_hunt_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(unfold TreasureBuilding in *; lia).
Qed.

Lemma proof_of_treasure_hunt_entail_wit_1 : treasure_hunt_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_treasure_hunt_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_treasure_hunt_entail_wit_1_split_goal_2.
Qed.

Lemma proof_of_treasure_hunt_entail_wit_2_split_goal_1 : treasure_hunt_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: unfold sublist; simpl; reflexivity.
Qed.

Lemma proof_of_treasure_hunt_entail_wit_2_split_goal_spatial : treasure_hunt_entail_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (IntArray2.full_split_to_missing_i stairs floor n m ss ltac:(lia)).
  sep_apply_l_atomic (IntArray2.full_split_to_missing_i signs floor n m xs ltac:(lia)).
  unfold IntArray2.row_addr.
  sep_apply_l_atomic (IntArray2.ElemArray.full_to_seg (stairs + floor * m * sizeof(INT)) m (Znth floor ss (@nil Z))).
  sep_apply_l_atomic (IntArray2.ElemArray.full_to_seg (signs + floor * m * sizeof(INT)) m (Znth floor xs (@nil Z))).
  rewrite (IntArray.seg_0_shift stairs (floor*m) (floor*m+m) (Znth floor ss (@nil Z))).
  rewrite (IntArray.seg_0_shift signs (floor*m) (floor*m+m) (Znth floor xs (@nil Z))).
  replace (floor*m+m-floor*m) with m by lia.
  change IntArray2.ElemArray.seg with IntArray.seg.
  cancel.
Qed.

Lemma proof_of_treasure_hunt_entail_wit_2 : treasure_hunt_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_treasure_hunt_entail_wit_2_split_goal_spatial.
  - Goal_apply proof_of_treasure_hunt_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_treasure_hunt_entail_wit_3_split_goal_1 : treasure_hunt_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (floor*m+j-floor*m) with j by lia.
  rewrite sum_prefix_step_default__count_statistics by lia.
  lia.
Qed.

Lemma proof_of_treasure_hunt_entail_wit_3_split_goal_2 : treasure_hunt_entail_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TreasureBuilding in PreH17.
  destruct PreH17 as [Hn0 [Hn1 [Hm0 [Hm1 [Hstairs Hrest]]]]].
  pose proof (Hstairs floor j ltac:(lia)) as Hentry.
  replace (floor*m+j-floor*m) with j by lia.
  lia.
Qed.

Lemma proof_of_treasure_hunt_entail_wit_3_split_goal_3 : treasure_hunt_entail_wit_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TreasureBuilding in PreH17.
  destruct PreH17 as [Hn0 [Hn1 [Hm0 [Hm1 [Hstairs Hrest]]]]].
  pose proof (Hstairs floor j ltac:(lia)) as Hentry.
  replace (floor*m+j-floor*m) with j by lia.
  lia.
Qed.

Lemma proof_of_treasure_hunt_entail_wit_3 : treasure_hunt_entail_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_treasure_hunt_entail_wit_3_split_goal_1.
  - Goal_apply proof_of_treasure_hunt_entail_wit_3_split_goal_2.
  - Goal_apply proof_of_treasure_hunt_entail_wit_3_split_goal_3.
Qed.

Lemma proof_of_treasure_hunt_entail_wit_4 : treasure_hunt_entail_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with H : TreasureBuilding _ _ _ _ |- _ => pose proof H as Hbuilding end.
  destruct Hbuilding as [Hn1 [Hnmax [Hm1 [Hmmax [Hstairs [Hsigns Hrows]]]]]].
  prop_apply_p (IntArray.seg_Zlength stairs base (base + m) (Znth floor ss nil)).
  Intros_p Hrowlen.
  assert (Hj : j = m) by lia.
  assert (Hprefix : sublist 0 j (Znth floor ss nil) = Znth floor ss nil).
  { apply sublist_self. lia. }
  rewrite Hprefix in PreH15.
  pose proof (Hrows floor ltac:(lia)) as Hpositive.
  pose proof (Hsigns floor pos ltac:(lia)) as Hsign.
  replace (base + pos - base) with pos by lia.
  pose proof (Z.rem_bound_pos (answer + Znth pos (Znth floor xs nil) 0) 20123 ltac:(lia) ltac:(lia)) as Hanswer.
  pose proof (Z.rem_bound_pos (Znth pos (Znth floor xs nil) 0 - 1) count ltac:(lia) ltac:(lia)) as Hneed.
  pose proof (Z.rem_bound_pos pos m ltac:(lia) ltac:(lia)) as Hroom.
  assert (Hzero : CircularStairCount (Znth floor ss nil) m pos 0 = 0).
  { unfold CircularStairCount. apply SumLib.ZRange.sum_Z_range_empty. lia. }
  Exists answer.
  split_pure_spatial.
  - cancel.
    cancel (IntArray2.missing_i stairs floor 0 n m ss).
    cancel (IntArray.seg stairs base (base + m) (Znth floor ss nil)).
  - split_pures; dump_pre_spatial; auto; try lia.
    all: rewrite Z.add_0_r; lia.
Qed.

Lemma proof_of_treasure_hunt_entail_wit_5_1 : treasure_hunt_entail_wit_5_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.seg_Zlength stairs base (base+m) (Znth floor ss nil)).
  Intros_p Hlen.
  replace (base+Z.rem (pos+offset) m-base) with (Z.rem (pos+offset) m) in PreH1 by lia.
  assert (Hremcur : Z.rem (pos+offset) m = (pos+offset) mod m)
    by (apply Z.rem_mod_nonneg; lia).
  assert (Hremx : Z.rem (x-1) count = (x-1) mod count)
    by (apply Z.rem_mod_nonneg; lia).
  rewrite Hremcur in PreH1. rewrite Hremx in PreH29.
  assert (Hoffset : offset < m).
  { destruct (Z.eq_dec offset m) as [Heq|Hneq]; [|lia].
    rewrite Heq in PreH29.
    rewrite circular_stair_count_full_cycle__cyclic_journey in PreH29 by lia.
    pose proof (Z.mod_pos_bound (x-1) count ltac:(lia)). lia. }
  pose proof (circular_stair_count_step__cyclic_journey
    (Znth floor ss nil) m pos offset ltac:(lia)) as Hstep.
  rewrite PreH1 in Hstep.
  pose proof (Z.mod_pos_bound (pos+(offset+1)) m ltac:(lia)) as Hmod.
  assert (Hlast : need-1=0 -> 1<=offset+1 /\
    Znth (Z.rem (pos+(offset+1)-1) m) (Znth floor ss nil) 0=1).
  { intros _. split; [lia|]. replace (pos+(offset+1)-1) with (pos+offset) by lia.
    rewrite Hremcur. exact PreH1. }
  Exists oldkey.
  rewrite Hremx.
  assert (Hremnext : Z.rem (pos+(offset+1)) m = (pos+(offset+1)) mod m)
    by (apply Z.rem_mod_nonneg; lia).
  rewrite Hremnext.
  split_pure_spatial.
  - cancel (IntArray.seg stairs base (base+m) (Znth floor ss nil)).
    cancel (IntArray2.missing_i stairs floor 0 n m ss).
    cancel (IntArray2.missing_i signs floor 0 n m xs).
    cancel (IntArray.seg signs base (base+m) (Znth floor xs nil)).
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_treasure_hunt_entail_wit_5_2 : treasure_hunt_entail_wit_5_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.seg_Zlength stairs base (base+m) (Znth floor ss nil)).
  Intros_p Hlen.
  replace (base+Z.rem (pos+offset) m-base) with (Z.rem (pos+offset) m) in PreH1 by lia.
  assert (Hremcur : Z.rem (pos+offset) m = (pos+offset) mod m)
    by (apply Z.rem_mod_nonneg; lia).
  assert (Hremx : Z.rem (x-1) count = (x-1) mod count)
    by (apply Z.rem_mod_nonneg; lia).
  rewrite Hremcur in PreH1. rewrite Hremx in PreH29.
  assert (Hoffset : offset < m).
  { destruct (Z.eq_dec offset m) as [Heq|Hneq]; [|lia].
    rewrite Heq in PreH29.
    rewrite circular_stair_count_full_cycle__cyclic_journey in PreH29 by lia.
    pose proof (Z.mod_pos_bound (x-1) count ltac:(lia)). lia. }
  assert (Hstairs : 0 <= Znth ((pos+offset) mod m) (Znth floor ss nil) 0 <= 1).
  { destruct PreH31 as [_ [_ [_ [_ [Hstairs _]]]]].
    apply Hstairs; lia. }
  assert (Hzero : Znth ((pos+offset) mod m) (Znth floor ss nil) 0=0) by lia.
  pose proof (circular_stair_count_step__cyclic_journey
    (Znth floor ss nil) m pos offset ltac:(lia)) as Hstep.
  rewrite Hzero in Hstep.
  pose proof (Z.mod_pos_bound (pos+(offset+1)) m ltac:(lia)) as Hmod.
  Exists oldkey.
  rewrite Hremx.
  assert (Hremnext : Z.rem (pos+(offset+1)) m = (pos+(offset+1)) mod m)
    by (apply Z.rem_mod_nonneg; lia).
  rewrite Hremnext.
  split_pure_spatial.
  - cancel (IntArray.seg stairs base (base+m) (Znth floor ss nil)).
    cancel (IntArray2.missing_i stairs floor 0 n m ss).
    cancel (IntArray2.missing_i signs floor 0 n m xs).
    cancel (IntArray.seg signs base (base+m) (Znth floor xs nil)).
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_treasure_hunt_entail_wit_6_split_goal_1 : treasure_hunt_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.seg_Zlength stairs base (base + m) (Znth floor ss nil)).
  Intros_p Hlen.
  dump_pre_spatial.
  assert (Hneed : need = 0) by lia.
  destruct (PreH29 Hneed) as [Hoffset Hstair].
  pose proof PreH30 as Hbuilding.
  destruct Hbuilding as [_ [_ [Hm _]]].
  rewrite Z.rem_mod_nonneg in Hstair by lia.
  rewrite Z.rem_mod_nonneg in PreH28 by lia.
  rewrite !Z.rem_mod_nonneg by lia.
  assert (Hdestination : StairDestination (Znth floor ss nil) m pos x
    ((pos+offset-1) mod m)).
  { eapply stair_destination_reduced__cyclic_journey.
    - lia.
    - lia.
    - lia.
    - rewrite <- PreH19. lia.
    - exact PreH12.
    - lia.
    - exact Hstair.
    - rewrite <- PreH19. lia. }
  rewrite PreH14.
  eapply treasure_journey_append__cyclic_journey.
  - exact PreH4.
  - exact PreH11.
  - apply Z.mod_pos_bound. lia.
  - rewrite <- PreH14. exact Hdestination.
Qed.

Lemma proof_of_treasure_hunt_entail_wit_6_split_goal_2 : treasure_hunt_entail_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  destruct PreH30 as [_ [_ [Hm _]]].
  assert (Hneed : need = 0) by lia.
  destruct (PreH29 Hneed) as [Hoffset _].
  rewrite Z.rem_mod_nonneg by lia.
  pose proof (Z.mod_pos_bound (pos+offset-1) m ltac:(lia)). lia.
Qed.

Lemma proof_of_treasure_hunt_entail_wit_6_split_goal_3 : treasure_hunt_entail_wit_6_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  destruct PreH30 as [_ [_ [Hm _]]].
  assert (Hneed : need = 0) by lia.
  destruct (PreH29 Hneed) as [Hoffset _].
  rewrite Z.rem_mod_nonneg by lia.
  pose proof (Z.mod_pos_bound (pos+offset-1) m ltac:(lia)). lia.
Qed.

Lemma proof_of_treasure_hunt_entail_wit_6_split_goal_spatial : treasure_hunt_entail_wit_6_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (IntArray.seg_to_full stairs base (base+m) (Znth floor ss nil)).
  sep_apply_l_atomic (IntArray.seg_to_full signs base (base+m) (Znth floor xs nil)).
  replace (base+m-base) with m by lia.
  rewrite PreH6.
  change (IntArray2.ElemArray.full (IntArray2.row_addr signs m floor) m (Znth floor xs nil) **
    (IntArray2.ElemArray.full (IntArray2.row_addr stairs m floor) m (Znth floor ss nil) **
    (IntArray2.missing_i stairs floor 0 n m ss **
     IntArray2.missing_i signs floor 0 n m xs)) |--
    IntArray2.full stairs n m ss ** IntArray2.full signs n m xs).  sep_apply_l_atomic (IntArray2.missing_i_merge_to_full stairs floor n m ss (Znth floor ss nil) ltac:(lia)).
  sep_apply_l_atomic (IntArray2.missing_i_merge_to_full signs floor n m xs (Znth floor xs nil) ltac:(lia)).
  rewrite !replace_Znth_Znth.
  cancel (IntArray2.full stairs n m ss).
  cancel (IntArray2.full signs n m xs).
Qed.

Lemma proof_of_treasure_hunt_entail_wit_6 : treasure_hunt_entail_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_treasure_hunt_entail_wit_6_split_goal_spatial.
  - Goal_apply proof_of_treasure_hunt_entail_wit_6_split_goal_1.
  - Goal_apply proof_of_treasure_hunt_entail_wit_6_split_goal_2.
  - Goal_apply proof_of_treasure_hunt_entail_wit_6_split_goal_3.
Qed.

Lemma proof_of_treasure_hunt_return_wit_1 : treasure_hunt_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists pos.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    replace n with floor by lia. assumption.
Qed.
