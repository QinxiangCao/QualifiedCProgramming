From SimpleC.Verification Require Import VCPrelude.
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
From SimpleC.EE.LLM_bench.NOIP.y2022.P8866 Require Import meow_goal.
From SimpleC.EE.LLM_bench.NOIP.y2022.P8866 Require Import meow_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2022.P8866.meow_lib.
Local Open Scope sac.

Lemma proof_of_refresh_entail_wit_1_1 : refresh_entail_wit_1_1.
Proof.
  LLM_pre_process ltac:(idtac).
  Unshelve.
  pose proof (meow_available_observations__refresh_observe
    300 pv nx av h stack ltac:(lia) PreH4 ltac:(lia) PreH12)
    as [Hhead [Hflag [Hlinks Hread]]].
  assert (Hw : 0 = MeowWanted stack sp sz).
  { unfold MeowWanted. rewrite PreH1, Z.eqb_refl. reflexivity. }
  assert (Hb : Znth stack av 0 = 1 ->
    ((0 <= Znth stack pv 0 /\ Znth stack pv 0 <= 300) /\
      0 <= Znth stack nx 0) /\ Znth stack nx 0 <= 300).
  { intros Ha. destruct (Hlinks Ha) as [Hp [Hn Hneq]]. lia. }
  destruct Hflag as [Hzero|Hone].
  - Right. split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial; first [assumption | lia].
  - Left. split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_refresh_entail_wit_1_2 : refresh_entail_wit_1_2.
Proof.
  LLM_pre_process ltac:(idtac).
  Unshelve.
  pose proof (meow_available_observations__refresh_observe
    300 pv nx av h stack ltac:(lia) PreH5 ltac:(lia) PreH13)
    as [Hhead [Hflag [Hlinks Hread]]].
  assert (Hw : 1 = MeowWanted stack sp sz).
  { unfold MeowWanted.
    assert (Heq : Z.eqb stack sp = false) by
      (apply Z.eqb_neq; exact PreH2).
    assert (Hlt : Z.ltb (Znth stack sz 0) 2 = true) by
      (apply Z.ltb_lt; exact PreH1).
    rewrite Heq,Hlt. reflexivity. }
  assert (Hb : Znth stack av 0 = 1 ->
    ((0 <= Znth stack pv 0 /\ Znth stack pv 0 <= 300) /\
      0 <= Znth stack nx 0) /\ Znth stack nx 0 <= 300).
  { intros Ha. destruct (Hlinks Ha) as [Hp [Hn Hneq]]. lia. }
  destruct Hflag as [Hzero|Hone].
  - Right. split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial; first [assumption | lia].
  - Left. split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_refresh_entail_wit_1_3 : refresh_entail_wit_1_3.
Proof.
  LLM_pre_process ltac:(idtac).
  Unshelve.
  pose proof (meow_available_observations__refresh_observe
    300 pv nx av h stack ltac:(lia) PreH5 ltac:(lia) PreH13)
    as [Hhead [Hflag [Hlinks Hread]]].
  assert (Hw : 0 = MeowWanted stack sp sz).
  { unfold MeowWanted.
    assert (Heq : Z.eqb stack sp = false) by
      (apply Z.eqb_neq; exact PreH2).
    assert (Hlt : Z.ltb (Znth stack sz 0) 2 = false) by
      (apply Z.ltb_ge; lia).
    rewrite Heq,Hlt. reflexivity. }
  assert (Hb : Znth stack av 0 = 1 ->
    ((0 <= Znth stack pv 0 /\ Znth stack pv 0 <= 300) /\
      0 <= Znth stack nx 0) /\ Znth stack nx 0 <= 300).
  { intros Ha. destruct (Hlinks Ha) as [Hp [Hn Hneq]]. lia. }
  destruct Hflag as [Hzero|Hone].
  - Right. split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial; first [assumption | lia].
  - Left. split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_refresh_return_wit_1_split_goal_1 : refresh_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  Unshelve.
  rewrite PreH1, replace_Znth_Znth. exact PreH20.
Qed.

Lemma proof_of_refresh_return_wit_1_split_goal_2 : refresh_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  Unshelve.
  rewrite Zlength_replace_Znth. exact PreH5.
Qed.

Lemma proof_of_refresh_return_wit_1_split_goal_3 : refresh_return_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(idtac).
  Unshelve.
  rewrite PreH1, replace_Znth_Znth. reflexivity.
Qed.

Lemma proof_of_refresh_return_wit_1 : refresh_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_refresh_return_wit_1_split_goal_1.
  - Goal_apply proof_of_refresh_return_wit_1_split_goal_2.
  - Goal_apply proof_of_refresh_return_wit_1_split_goal_3.
Qed.

Lemma proof_of_refresh_return_wit_2_split_goal_1 : refresh_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  Unshelve.
  rewrite PreH1, replace_Znth_Znth. exact PreH20.
Qed.

Lemma proof_of_refresh_return_wit_2_split_goal_2 : refresh_return_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  Unshelve.
  rewrite Zlength_replace_Znth. exact PreH5.
Qed.

Lemma proof_of_refresh_return_wit_2_split_goal_3 : refresh_return_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(idtac).
  Unshelve.
  rewrite PreH1, replace_Znth_Znth. reflexivity.
Qed.

Lemma proof_of_refresh_return_wit_2 : refresh_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_refresh_return_wit_2_split_goal_1.
  - Goal_apply proof_of_refresh_return_wit_2_split_goal_2.
  - Goal_apply proof_of_refresh_return_wit_2_split_goal_3.
Qed.

Lemma proof_of_refresh_return_wit_3_split_goal_1 : refresh_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hw : wanted = 1) by lia.
  rewrite Hw.
  pose proof (meow_available_insert_head__refresh_links 300 pv nx av h stack
    PreH3 PreH4 PreH5 ltac:(lia) PreH20 PreH17) as Hnew.
  rewrite (proj2 (Z.eqb_neq h 0) PreH22) in Hnew. exact Hnew.
Qed.

Lemma proof_of_refresh_return_wit_3_split_goal_2 : refresh_return_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Zlength_replace_Znth. lia.
Qed.

Lemma proof_of_refresh_return_wit_3_split_goal_3 : refresh_return_wit_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Zlength_replace_Znth. lia.
Qed.

Lemma proof_of_refresh_return_wit_3_split_goal_4 : refresh_return_wit_3_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Zlength_replace_Znth. lia.
Qed.

Lemma proof_of_refresh_return_wit_3 : refresh_return_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_refresh_return_wit_3_split_goal_1.
  - Goal_apply proof_of_refresh_return_wit_3_split_goal_2.
  - Goal_apply proof_of_refresh_return_wit_3_split_goal_3.
  - Goal_apply proof_of_refresh_return_wit_3_split_goal_4.
Qed.

Lemma proof_of_refresh_return_wit_4_split_goal_1 : refresh_return_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hw : wanted = 1) by lia.
  rewrite Hw.
  pose proof (meow_available_insert_head__refresh_links 300 pv nx av h stack
    PreH3 PreH4 PreH5 ltac:(lia) PreH20 PreH17) as Hnew.
  rewrite PreH22, Z.eqb_refl in Hnew. exact Hnew.
Qed.

Lemma proof_of_refresh_return_wit_4_split_goal_2 : refresh_return_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Zlength_replace_Znth. lia.
Qed.

Lemma proof_of_refresh_return_wit_4_split_goal_3 : refresh_return_wit_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Zlength_replace_Znth. lia.
Qed.

Lemma proof_of_refresh_return_wit_4_split_goal_4 : refresh_return_wit_4_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Zlength_replace_Znth. lia.
Qed.

Lemma proof_of_refresh_return_wit_4 : refresh_return_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_refresh_return_wit_4_split_goal_1.
  - Goal_apply proof_of_refresh_return_wit_4_split_goal_2.
  - Goal_apply proof_of_refresh_return_wit_4_split_goal_3.
  - Goal_apply proof_of_refresh_return_wit_4_split_goal_4.
Qed.

Lemma proof_of_refresh_return_wit_5_split_goal_1 : refresh_return_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH19 PreH17) as Hbridge.
  assert (Hns : Znth stack nx 0 <> 0) by congruence.
  rewrite Hbridge.
  pose proof (meow_available_delete_node__refresh_links 300 pv nx av h stack
    PreH3 PreH4 PreH5 ltac:(lia) PreH20 PreH17) as Hnew.
  rewrite (proj2 (Z.eqb_neq _ 0) PreH22),
    (proj2 (Z.eqb_neq _ 0) Hns) in Hnew. exact Hnew.
Qed.

Lemma proof_of_refresh_return_wit_5_split_goal_2 : refresh_return_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Zlength_replace_Znth. lia.
Qed.

Lemma proof_of_refresh_return_wit_5_split_goal_3 : refresh_return_wit_5_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Zlength_replace_Znth. lia.
Qed.

Lemma proof_of_refresh_return_wit_5_split_goal_4 : refresh_return_wit_5_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Zlength_replace_Znth. lia.
Qed.

Lemma proof_of_refresh_return_wit_5 : refresh_return_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_refresh_return_wit_5_split_goal_1.
  - Goal_apply proof_of_refresh_return_wit_5_split_goal_2.
  - Goal_apply proof_of_refresh_return_wit_5_split_goal_3.
  - Goal_apply proof_of_refresh_return_wit_5_split_goal_4.
Qed.

Lemma proof_of_refresh_return_wit_6_split_goal_1 : refresh_return_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (meow_available_delete_node__refresh_links 300 pv nx av h stack
    PreH3 PreH4 PreH5 ltac:(lia) PreH20 PreH17) as Hnew.
  rewrite PreH22, Z.eqb_refl,
    (proj2 (Z.eqb_neq _ 0) PreH23) in Hnew. exact Hnew.
Qed.

Lemma proof_of_refresh_return_wit_6_split_goal_2 : refresh_return_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Zlength_replace_Znth. lia.
Qed.

Lemma proof_of_refresh_return_wit_6_split_goal_3 : refresh_return_wit_6_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Zlength_replace_Znth. lia.
Qed.

Lemma proof_of_refresh_return_wit_6 : refresh_return_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_refresh_return_wit_6_split_goal_1.
  - Goal_apply proof_of_refresh_return_wit_6_split_goal_2.
  - Goal_apply proof_of_refresh_return_wit_6_split_goal_3.
Qed.

Lemma proof_of_refresh_return_wit_7_split_goal_1 : refresh_return_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH19 PreH17) as Hbridge.
  assert (Hns : Znth stack nx 0 = 0) by congruence.
  pose proof (meow_available_delete_node__refresh_links 300 pv nx av h stack
    PreH3 PreH4 PreH5 ltac:(lia) PreH20 PreH17) as Hnew.
  rewrite Hns in *. rewrite Z.eqb_refl,
    (proj2 (Z.eqb_neq _ 0) PreH22) in Hnew. exact Hnew.
Qed.

Lemma proof_of_refresh_return_wit_7_split_goal_2 : refresh_return_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Zlength_replace_Znth. lia.
Qed.

Lemma proof_of_refresh_return_wit_7_split_goal_3 : refresh_return_wit_7_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Zlength_replace_Znth. lia.
Qed.

Lemma proof_of_refresh_return_wit_7 : refresh_return_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_refresh_return_wit_7_split_goal_1.
  - Goal_apply proof_of_refresh_return_wit_7_split_goal_2.
  - Goal_apply proof_of_refresh_return_wit_7_split_goal_3.
Qed.

Lemma proof_of_refresh_return_wit_8_split_goal_1 : refresh_return_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (meow_available_delete_node__refresh_links 300 pv nx av h stack
    PreH3 PreH4 PreH5 ltac:(lia) PreH20 PreH17) as Hnew.
  rewrite PreH22, PreH23, Z.eqb_refl in Hnew. exact Hnew.
Qed.

Lemma proof_of_refresh_return_wit_8_split_goal_2 : refresh_return_wit_8_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Zlength_replace_Znth. lia.
Qed.

Lemma proof_of_refresh_return_wit_8 : refresh_return_wit_8.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_refresh_return_wit_8_split_goal_1.
  - Goal_apply proof_of_refresh_return_wit_8_split_goal_2.
Qed.

Lemma proof_of_record_push_entail_wit_1_split_goal_1 : record_push_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with H : _ /\ _ |- _ => destruct H as [Hnz Hne] end.
  assert (Hnot : Znth stack sz 0 <> 3).
  { intro E. specialize (PreH18 E). rewrite E in Hne. cbn in Hne. contradiction. }
  lia.
Qed.

Lemma proof_of_record_push_entail_wit_1_split_goal_2 : record_push_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_record_push_entail_wit_1_split_goal_3 : record_push_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply meow_rows_replace__record_push; [exact PreH7 | lia |].
  rewrite !Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_record_push_entail_wit_1_split_goal_4 : record_push_entail_wit_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH7 as [Hlen Hwidth].
  repeat rewrite Znth_replace_Znth_Same by (rewrite ?Zlength_replace_Znth; lia).
  repeat rewrite meow_replace_twice__record_push.
  rewrite meow_three_field_write__record_push.
  - reflexivity.
  - rewrite (meow_nth_default__record_push log cnt inhabitant (@nil Z)) by lia.
    apply Hwidth. lia.
Qed.

Lemma proof_of_record_push_entail_wit_1 : record_push_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_record_push_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_record_push_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_record_push_entail_wit_1_split_goal_3.
  - Goal_apply proof_of_record_push_entail_wit_1_split_goal_4.
Qed.

Lemma proof_of_record_push_return_wit_1_split_goal_1 : record_push_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MeowPushUpdate. left.
  assert (Hrow : Znth stack tb (@nil Z) = Znth stack tb inhabitant).
  { apply meow_nth_default__record_push. destruct PreH16 as [Hlen _]. lia. }
  rewrite Hrow. repeat split; auto; lia.
Qed.

Lemma proof_of_record_push_return_wit_1_split_goal_2 : record_push_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth. assumption.
Qed.

Lemma proof_of_record_push_return_wit_1 : record_push_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_record_push_return_wit_1_split_goal_1.
  - Goal_apply proof_of_record_push_return_wit_1_split_goal_2.
Qed.

Lemma proof_of_record_push_return_wit_2_split_goal_1 : record_push_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hrow : Znth stack tb (@nil Z) = Znth stack tb inhabitant).
  { apply meow_nth_default__record_push. destruct PreH15 as [Hlen _]. lia. }
  unfold MeowPushUpdate. right. split.
  - left; exact PreH9.
  - split.
    + rewrite PreH9. reflexivity.
    + split; [rewrite Hrow; rewrite PreH9; reflexivity | reflexivity].
Qed.

Lemma proof_of_record_push_return_wit_2_split_goal_2 : record_push_return_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply meow_rows_replace__record_push; [exact PreH15 | lia |].
  rewrite Zlength_replace_Znth.
  rewrite (meow_nth_default__record_push tb stack inhabitant (@nil Z))
    by (destruct PreH15 as [Hlen _]; lia).
  apply (proj2 PreH15). lia.
Qed.

Lemma proof_of_record_push_return_wit_2_split_goal_3 : record_push_return_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth. assumption.
Qed.

Lemma proof_of_record_push_return_wit_2 : record_push_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_record_push_return_wit_2_split_goal_1.
  - Goal_apply proof_of_record_push_return_wit_2_split_goal_2.
  - Goal_apply proof_of_record_push_return_wit_2_split_goal_3.
Qed.

Lemma proof_of_record_push_return_wit_3_split_goal_1 : record_push_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hrow : Znth stack tb (@nil Z) = Znth stack tb inhabitant).
  { apply meow_nth_default__record_push. destruct PreH16 as [Hlen _]. lia. }
  unfold MeowPushUpdate. right. split.
  - right. rewrite Hrow. exact PreH9.
  - split.
    + reflexivity.
    + split; [rewrite Hrow; reflexivity | reflexivity].
Qed.

Lemma proof_of_record_push_return_wit_3_split_goal_2 : record_push_return_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply meow_rows_replace__record_push; [exact PreH16 | lia |].
  rewrite Zlength_replace_Znth.
  rewrite (meow_nth_default__record_push tb stack inhabitant (@nil Z))
    by (destruct PreH16 as [Hlen _]; lia).
  apply (proj2 PreH16). lia.
Qed.

Lemma proof_of_record_push_return_wit_3_split_goal_3 : record_push_return_wit_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth. assumption.
Qed.

Lemma proof_of_record_push_return_wit_3 : record_push_return_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_record_push_return_wit_3_split_goal_1.
  - Goal_apply proof_of_record_push_return_wit_3_split_goal_2.
  - Goal_apply proof_of_record_push_return_wit_3_split_goal_3.
Qed.

Lemma proof_of_record_push_partial_solve_wit_20_pure_split_goal_1 : record_push_partial_solve_wit_20_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Zlength_replace_Znth. assumption.
Qed.

Lemma proof_of_record_push_partial_solve_wit_20_pure_split_goal_2 : record_push_partial_solve_wit_20_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Same by lia. lia.
Qed.

Lemma proof_of_record_push_partial_solve_wit_20_pure_split_goal_3 : record_push_partial_solve_wit_20_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Same by lia. lia.
Qed.

Lemma proof_of_record_push_partial_solve_wit_20_pure : record_push_partial_solve_wit_20_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_record_push_partial_solve_wit_20_pure_split_goal_1.
  - Goal_apply proof_of_record_push_partial_solve_wit_20_pure_split_goal_2.
  - Goal_apply proof_of_record_push_partial_solve_wit_20_pure_split_goal_3.
Qed.

Lemma proof_of_record_push_partial_solve_wit_21_pure_split_goal_1 : record_push_partial_solve_wit_21_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Zlength_replace_Znth. assumption.
Qed.

Lemma proof_of_record_push_partial_solve_wit_21_pure_split_goal_2 : record_push_partial_solve_wit_21_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Same by lia. lia.
Qed.

Lemma proof_of_record_push_partial_solve_wit_21_pure_split_goal_3 : record_push_partial_solve_wit_21_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Same by lia. lia.
Qed.

Lemma proof_of_record_push_partial_solve_wit_21_pure : record_push_partial_solve_wit_21_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_record_push_partial_solve_wit_21_pure_split_goal_1.
  - Goal_apply proof_of_record_push_partial_solve_wit_21_pure_split_goal_2.
  - Goal_apply proof_of_record_push_partial_solve_wit_21_pure_split_goal_3.
Qed.

Lemma proof_of_record_push_partial_solve_wit_22_pure_split_goal_1 : record_push_partial_solve_wit_22_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Zlength_replace_Znth. assumption.
Qed.

Lemma proof_of_record_push_partial_solve_wit_22_pure_split_goal_2 : record_push_partial_solve_wit_22_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  specialize (PreH33 (conj PreH12 PreH11)).
  rewrite Znth_replace_Znth_Same by lia. lia.
Qed.

Lemma proof_of_record_push_partial_solve_wit_22_pure_split_goal_3 : record_push_partial_solve_wit_22_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  specialize (PreH33 (conj PreH12 PreH11)).
  rewrite Znth_replace_Znth_Same by lia. lia.
Qed.

Lemma proof_of_record_push_partial_solve_wit_22_pure : record_push_partial_solve_wit_22_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_record_push_partial_solve_wit_22_pure_split_goal_1.
  - Goal_apply proof_of_record_push_partial_solve_wit_22_pure_split_goal_2.
  - Goal_apply proof_of_record_push_partial_solve_wit_22_pure_split_goal_3.
Qed.

Lemma proof_of_remove_bottom_safety_wit_14_split_goal_1 : remove_bottom_safety_wit_14_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try dump_pre_spatial.
  all: repeat rewrite Zlength_replace_Znth in *.
  all: repeat first [rewrite Znth_replace_Znth_Same by (repeat rewrite Zlength_replace_Znth; lia) | rewrite Znth_replace_Znth_Diff by (repeat rewrite Zlength_replace_Znth; lia)].
  all: lia.
Qed.

Lemma proof_of_remove_bottom_safety_wit_14_split_goal_2 : remove_bottom_safety_wit_14_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try dump_pre_spatial.
  all: repeat rewrite Zlength_replace_Znth in *.
  all: repeat first [rewrite Znth_replace_Znth_Same by (repeat rewrite Zlength_replace_Znth; lia) | rewrite Znth_replace_Znth_Diff by (repeat rewrite Zlength_replace_Znth; lia)].
  all: lia.
Qed.

Lemma proof_of_remove_bottom_safety_wit_14 : remove_bottom_safety_wit_14.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_remove_bottom_safety_wit_14_split_goal_1.
  - Goal_apply proof_of_remove_bottom_safety_wit_14_split_goal_2.
Qed.

Lemma proof_of_remove_bottom_entail_wit_1_split_goal_1 : remove_bottom_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite meow_wanted_spare__remove_bottom in PreH16; exact PreH16.
Qed.

Lemma proof_of_remove_bottom_entail_wit_1_split_goal_2 : remove_bottom_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (meow_empty_push__remove_bottom sp color sz tb lc sz1 tb1 lc1 PreH35 PreH15) as [_ [HT _]].
  all: rewrite HT.
  all: eapply meow_bottom_initial_cells__remove_bottom; [exact PreH6 | lia | lia | lia].
Qed.

Lemma proof_of_remove_bottom_entail_wit_1_split_goal_3 : remove_bottom_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try dump_pre_spatial.
  all: repeat rewrite Zlength_replace_Znth in *.
  all: repeat first [rewrite Znth_replace_Znth_Same by (repeat rewrite Zlength_replace_Znth; lia) | rewrite Znth_replace_Znth_Diff by (repeat rewrite Zlength_replace_Znth; lia)].
  all: try reflexivity.
  all: lia.
Qed.

Lemma proof_of_remove_bottom_entail_wit_1_split_goal_4 : remove_bottom_entail_wit_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try dump_pre_spatial.
  all: repeat rewrite Zlength_replace_Znth in *.
  all: repeat first [rewrite Znth_replace_Znth_Same by (repeat rewrite Zlength_replace_Znth; lia) | rewrite Znth_replace_Znth_Diff by (repeat rewrite Zlength_replace_Znth; lia)].
  all: try reflexivity.
  all: lia.
Qed.

Lemma proof_of_remove_bottom_entail_wit_1_split_goal_5 : remove_bottom_entail_wit_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try dump_pre_spatial.
  all: repeat rewrite Zlength_replace_Znth in *.
  all: repeat first [rewrite Znth_replace_Znth_Same by (repeat rewrite Zlength_replace_Znth; lia) | rewrite Znth_replace_Znth_Diff by (repeat rewrite Zlength_replace_Znth; lia)].
  all: try reflexivity.
  all: lia.
Qed.

Lemma proof_of_remove_bottom_entail_wit_1_split_goal_6 : remove_bottom_entail_wit_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try dump_pre_spatial.
  all: repeat rewrite Zlength_replace_Znth in *.
  all: repeat first [rewrite Znth_replace_Znth_Same by (repeat rewrite Zlength_replace_Znth; lia) | rewrite Znth_replace_Znth_Diff by (repeat rewrite Zlength_replace_Znth; lia)].
  all: try reflexivity.
  all: lia.
Qed.

Lemma proof_of_remove_bottom_entail_wit_1_split_goal_7 : remove_bottom_entail_wit_1_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: apply meow_rows_replace__remove_bottom; [exact PreH14 | lia | repeat rewrite Zlength_cons; rewrite Zlength_nil; lia].
Qed.

Lemma proof_of_remove_bottom_entail_wit_1_split_goal_8 : remove_bottom_entail_wit_1_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try dump_pre_spatial.
  all: repeat rewrite Zlength_replace_Znth in *.
  all: repeat first [rewrite Znth_replace_Znth_Same by (repeat rewrite Zlength_replace_Znth; lia) | rewrite Znth_replace_Znth_Diff by (repeat rewrite Zlength_replace_Znth; lia)].
  all: try reflexivity.
  all: lia.
Qed.

Lemma proof_of_remove_bottom_entail_wit_1_split_goal_9 : remove_bottom_entail_wit_1_split_goal_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try dump_pre_spatial.
  all: repeat rewrite Zlength_replace_Znth in *.
  all: repeat first [rewrite Znth_replace_Znth_Same by (repeat rewrite Zlength_replace_Znth; lia) | rewrite Znth_replace_Znth_Diff by (repeat rewrite Zlength_replace_Znth; lia)].
  all: try reflexivity.
  all: lia.
Qed.

Lemma proof_of_remove_bottom_entail_wit_1_split_goal_10 : remove_bottom_entail_wit_1_split_goal_10.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try dump_pre_spatial.
  all: repeat rewrite Zlength_replace_Znth in *.
  all: repeat first [rewrite Znth_replace_Znth_Same by (repeat rewrite Zlength_replace_Znth; lia) | rewrite Znth_replace_Znth_Diff by (repeat rewrite Zlength_replace_Znth; lia)].
  all: try reflexivity.
  all: lia.
Qed.

Lemma proof_of_remove_bottom_entail_wit_1_split_goal_11 : remove_bottom_entail_wit_1_split_goal_11.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (meow_empty_push__remove_bottom sp color sz tb lc sz1 tb1 lc1 PreH35 PreH15) as [Hs _]; exact Hs.
Qed.

Lemma proof_of_remove_bottom_entail_wit_1_split_goal_12 : remove_bottom_entail_wit_1_split_goal_12.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (meow_empty_push__remove_bottom sp color sz tb lc sz1 tb1 lc1 PreH35 PreH15) as [_ [_ Hl]]; exact Hl.
Qed.

Lemma proof_of_remove_bottom_entail_wit_1_split_goal_13 : remove_bottom_entail_wit_1_split_goal_13.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite meow_wanted_spare__remove_bottom; reflexivity.
Qed.

Lemma proof_of_remove_bottom_entail_wit_1_split_goal_14 : remove_bottom_entail_wit_1_split_goal_14.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: apply meow_bottom_log_write__remove_bottom with (count := 3000000); [exact PreH14 | lia].
Qed.

Lemma proof_of_remove_bottom_entail_wit_1 : remove_bottom_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_remove_bottom_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_remove_bottom_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_remove_bottom_entail_wit_1_split_goal_3.
  - Goal_apply proof_of_remove_bottom_entail_wit_1_split_goal_4.
  - Goal_apply proof_of_remove_bottom_entail_wit_1_split_goal_5.
  - Goal_apply proof_of_remove_bottom_entail_wit_1_split_goal_6.
  - Goal_apply proof_of_remove_bottom_entail_wit_1_split_goal_7.
  - Goal_apply proof_of_remove_bottom_entail_wit_1_split_goal_8.
  - Goal_apply proof_of_remove_bottom_entail_wit_1_split_goal_9.
  - Goal_apply proof_of_remove_bottom_entail_wit_1_split_goal_10.
  - Goal_apply proof_of_remove_bottom_entail_wit_1_split_goal_11.
  - Goal_apply proof_of_remove_bottom_entail_wit_1_split_goal_12.
  - Goal_apply proof_of_remove_bottom_entail_wit_1_split_goal_13.
  - Goal_apply proof_of_remove_bottom_entail_wit_1_split_goal_14.
Qed.

Lemma proof_of_remove_bottom_entail_wit_2_split_goal_1 : remove_bottom_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (proj1 PreH14) as Hlen.
  pose proof (proj2 PreH14 stack ltac:(lia)) as Hrow.
  rewrite (Znth_indep tc stack inhabitant (@nil Z) ltac:(lia)).
  destruct (Z.eq_dec t stack) as [Heq | Hneq].
  - subst t. rewrite Znth_replace_Znth_Same by lia.
    destruct (Z.eq_dec q (j - 1)) as [Heq | Hneq].
    + subst q. rewrite Znth_replace_Znth_Same by lia.
      destruct (PreH35 stack j ltac:(lia)) as [[_ _] Hj].
      specialize (Hj ltac:(lia)).
      replace (j - 1 + 1) with j by lia.
      split; [split; [intros; lia | intros; exact Hj] | intros; lia].
    + rewrite Znth_replace_Znth_Diff by lia.
      destruct (PreH35 stack q ltac:(lia)) as [[Hsp Hshift] Hother].
      split; [split; [intros; lia | intros; apply Hshift; lia] | intros; apply Hother; lia].
  - rewrite Znth_replace_Znth_Diff by lia.
    destruct (PreH35 t q ltac:(lia)) as [[Hsp Hshift] Hother].
    split; [split; [exact Hsp | intros; lia] | intros; apply Hother; lia].
Qed.

Lemma proof_of_remove_bottom_entail_wit_2_split_goal_2 : remove_bottom_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: apply meow_rows_cell_replace__remove_bottom; [exact PreH14 | lia].
Qed.

Lemma proof_of_remove_bottom_entail_wit_2 : remove_bottom_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_remove_bottom_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_remove_bottom_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_remove_bottom_return_wit_1_split_goal_1 : remove_bottom_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite meow_wanted_spare__remove_bottom in PreH8.
  all: rewrite meow_flag_collapse__remove_bottom in PreH8 by lia.
  all: exact PreH8.
Qed.

Lemma proof_of_remove_bottom_return_wit_1_split_goal_2 : remove_bottom_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold MeowBottomUpdate.
  split.
  - repeat first [rewrite Znth_replace_Znth_Same by (repeat rewrite Zlength_replace_Znth; lia) | rewrite Znth_replace_Znth_Diff by (repeat rewrite Zlength_replace_Znth; lia)].
    apply meow_bottom_size_flags__remove_bottom; lia.
  - split.
    + apply meow_replace_twice__remove_bottom.
    + eapply (meow_bottom_shift_exit__remove_bottom tb tc sz stack sp color j).
      * exact PreH38.
      * lia.
      * intros t q Ht Hq. apply PreH51. lia.
Qed.

Lemma proof_of_remove_bottom_return_wit_1_split_goal_3 : remove_bottom_return_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: repeat rewrite Zlength_replace_Znth; lia.
Qed.

Lemma proof_of_remove_bottom_return_wit_1_split_goal_4 : remove_bottom_return_wit_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: repeat rewrite Zlength_replace_Znth; lia.
Qed.

Lemma proof_of_remove_bottom_return_wit_1_split_goal_5 : remove_bottom_return_wit_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite meow_wanted_spare__remove_bottom.
  all: apply meow_flag_collapse__remove_bottom; lia.
Qed.

Lemma proof_of_remove_bottom_return_wit_1 : remove_bottom_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_remove_bottom_return_wit_1_split_goal_1.
  - Goal_apply proof_of_remove_bottom_return_wit_1_split_goal_2.
  - Goal_apply proof_of_remove_bottom_return_wit_1_split_goal_3.
  - Goal_apply proof_of_remove_bottom_return_wit_1_split_goal_4.
  - Goal_apply proof_of_remove_bottom_return_wit_1_split_goal_5.
Qed.

Lemma proof_of_remove_bottom_partial_solve_wit_13_pure_split_goal_1 : remove_bottom_partial_solve_wit_13_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try dump_pre_spatial.
  all: repeat rewrite Zlength_replace_Znth in *.
  all: repeat first [rewrite Znth_replace_Znth_Same by (repeat rewrite Zlength_replace_Znth; lia) | rewrite Znth_replace_Znth_Diff by (repeat rewrite Zlength_replace_Znth; lia)].
  all: lia.
Qed.

Lemma proof_of_remove_bottom_partial_solve_wit_13_pure_split_goal_2 : remove_bottom_partial_solve_wit_13_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try dump_pre_spatial.
  all: repeat rewrite Zlength_replace_Znth in *.
  all: repeat first [rewrite Znth_replace_Znth_Same by (repeat rewrite Zlength_replace_Znth; lia) | rewrite Znth_replace_Znth_Diff by (repeat rewrite Zlength_replace_Znth; lia)].
  all: lia.
Qed.

Lemma proof_of_remove_bottom_partial_solve_wit_13_pure_split_goal_3 : remove_bottom_partial_solve_wit_13_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try dump_pre_spatial.
  all: repeat rewrite Zlength_replace_Znth in *.
  all: repeat first [rewrite Znth_replace_Znth_Same by (repeat rewrite Zlength_replace_Znth; lia) | rewrite Znth_replace_Znth_Diff by (repeat rewrite Zlength_replace_Znth; lia)].
  all: lia.
Qed.

Lemma proof_of_remove_bottom_partial_solve_wit_13_pure : remove_bottom_partial_solve_wit_13_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_remove_bottom_partial_solve_wit_13_pure_split_goal_1.
  - Goal_apply proof_of_remove_bottom_partial_solve_wit_13_pure_split_goal_2.
  - Goal_apply proof_of_remove_bottom_partial_solve_wit_13_pure_split_goal_3.
Qed.

Lemma proof_of_remove_bottom_partial_solve_wit_14_pure_split_goal_1 : remove_bottom_partial_solve_wit_14_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try dump_pre_spatial.
  all: repeat rewrite Zlength_replace_Znth in *.
  all: repeat first [rewrite Znth_replace_Znth_Same by (repeat rewrite Zlength_replace_Znth; lia) | rewrite Znth_replace_Znth_Diff by (repeat rewrite Zlength_replace_Znth; lia)].
  all: lia.
Qed.

Lemma proof_of_remove_bottom_partial_solve_wit_14_pure_split_goal_2 : remove_bottom_partial_solve_wit_14_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try dump_pre_spatial.
  all: repeat rewrite Zlength_replace_Znth in *.
  all: repeat first [rewrite Znth_replace_Znth_Same by (repeat rewrite Zlength_replace_Znth; lia) | rewrite Znth_replace_Znth_Diff by (repeat rewrite Zlength_replace_Znth; lia)].
  all: lia.
Qed.

Lemma proof_of_remove_bottom_partial_solve_wit_14_pure : remove_bottom_partial_solve_wit_14_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_remove_bottom_partial_solve_wit_14_pure_split_goal_1.
  - Goal_apply proof_of_remove_bottom_partial_solve_wit_14_pure_split_goal_2.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_1_split_goal_1 : eliminate_cards_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: repeat intro; lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_1_split_goal_2 : eliminate_cards_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: reflexivity.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_1 : eliminate_cards_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_eliminate_cards_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_eliminate_cards_entail_wit_1_split_goal_2.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_2_split_goal_1 : eliminate_cards_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z_lt_ge_dec q reset) as [Hlt | Hge].
  - rewrite app_Znth1 by lia.
    match goal with H : forall q, 0 <= q < reset -> Znth q zs 0 = 0 |- _ => apply H; lia end.
  - rewrite app_Znth2 by lia.
    replace (q - Zlength zs) with 0 by lia. reflexivity.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_2_split_goal_2 : eliminate_cards_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_2 : eliminate_cards_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_eliminate_cards_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_eliminate_cards_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_3_split_goal_1 : eliminate_cards_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: repeat intro; lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_3_split_goal_2 : eliminate_cards_entail_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: repeat intro; apply PreH20; lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_3_split_goal_3 : eliminate_cards_entail_wit_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: reflexivity.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_3 : eliminate_cards_entail_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_eliminate_cards_entail_wit_3_split_goal_1.
  - Goal_apply proof_of_eliminate_cards_entail_wit_3_split_goal_2.
  - Goal_apply proof_of_eliminate_cards_entail_wit_3_split_goal_3.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_4_split_goal_1 : eliminate_cards_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z_lt_ge_dec q reset) as [Hlt | Hge].
  - rewrite app_Znth1 by lia.
    match goal with H : forall q, 0 <= q < reset -> Znth q zl 0 = 0 |- _ => apply H; lia end.
  - rewrite app_Znth2 by lia.
    replace (q - Zlength zl) with 0 by lia. reflexivity.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_4_split_goal_2 : eliminate_cards_entail_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_4 : eliminate_cards_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_eliminate_cards_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_eliminate_cards_entail_wit_4_split_goal_2.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_5_split_goal_1 : eliminate_cards_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: repeat intro; lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_5_split_goal_2 : eliminate_cards_entail_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: repeat intro; apply PreH22; lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_5_split_goal_3 : eliminate_cards_entail_wit_5_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: reflexivity.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_5 : eliminate_cards_entail_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_eliminate_cards_entail_wit_5_split_goal_1.
  - Goal_apply proof_of_eliminate_cards_entail_wit_5_split_goal_2.
  - Goal_apply proof_of_eliminate_cards_entail_wit_5_split_goal_3.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_6_split_goal_1 : eliminate_cards_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z_lt_ge_dec q reset) as [Hlt | Hge].
  - rewrite app_Znth1 by lia.
    match goal with H : forall q, 0 <= q < reset -> Znth q za 0 = 0 |- _ => apply H; lia end.
  - rewrite app_Znth2 by lia.
    replace (q - Zlength za) with 0 by lia. reflexivity.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_6_split_goal_2 : eliminate_cards_entail_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_6 : eliminate_cards_entail_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_eliminate_cards_entail_wit_6_split_goal_1.
  - Goal_apply proof_of_eliminate_cards_entail_wit_6_split_goal_2.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_7_split_goal_1 : eliminate_cards_entail_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: repeat intro; lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_7_split_goal_2 : eliminate_cards_entail_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: repeat intro; apply PreH24; lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_7 : eliminate_cards_entail_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_eliminate_cards_entail_wit_7_split_goal_1.
  - Goal_apply proof_of_eliminate_cards_entail_wit_7_split_goal_2.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_8_split_goal_1 : eliminate_cards_entail_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec q color) as [Heq | Hneq].
  - subst q. rewrite Znth_replace_Znth_Same by lia. reflexivity.
  - rewrite Znth_replace_Znth_Diff by lia. apply PreH25. lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_8_split_goal_2 : eliminate_cards_entail_wit_8_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  Unshelve.
  all: rewrite Zlength_replace_Znth; assumption.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_8 : eliminate_cards_entail_wit_8.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_eliminate_cards_entail_wit_8_split_goal_1.
  - Goal_apply proof_of_eliminate_cards_entail_wit_8_split_goal_2.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_9_split_goal_1 : eliminate_cards_entail_wit_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  Unshelve.
  all: lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_9_split_goal_2 : eliminate_cards_entail_wit_9_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  Unshelve.
  unfold MeowNextTable, MeowNextAt.
  intros c Hc.
  assert (Hnext : Znth c nc 0 = m) by (apply PreH25; lia).
  rewrite Hnext, PreH7.
  split; [lia |].
  split; [left; reflexivity |].
  intros j Hj. lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_9_split_goal_3 : eliminate_cards_entail_wit_9_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  Unshelve.
  all: apply PreH18; lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_9 : eliminate_cards_entail_wit_9.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_eliminate_cards_entail_wit_9_split_goal_1.
  - Goal_apply proof_of_eliminate_cards_entail_wit_9_split_goal_2.
  - Goal_apply proof_of_eliminate_cards_entail_wit_9_split_goal_3.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_10_split_goal_1 : eliminate_cards_entail_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (Z.eq_dec q i) as [Heq | Hneq].
  - subst q. rewrite Znth_replace_Znth_Same by lia.
    apply PreH26. apply PreH22. lia.
  - rewrite Znth_replace_Znth_Diff by lia. apply PreH27. lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_10_split_goal_2 : eliminate_cards_entail_wit_10_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  Unshelve.
  replace ((i - 1) + 1) with i by lia.
  apply meow_reverse_next_table__next_occurrences.
  - rewrite PreH7. lia.
  - apply PreH22. lia.
  - rewrite PreH5. lia.
  - exact PreH26.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_10_split_goal_3 : eliminate_cards_entail_wit_10_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  Unshelve.
  all: apply PreH18; lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_10_split_goal_4 : eliminate_cards_entail_wit_10_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  Unshelve.
  all: rewrite Zlength_replace_Znth; assumption.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_10_split_goal_5 : eliminate_cards_entail_wit_10_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia).
  Unshelve.
  all: rewrite Zlength_replace_Znth; assumption.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_10 : eliminate_cards_entail_wit_10.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_eliminate_cards_entail_wit_10_split_goal_1.
  - Goal_apply proof_of_eliminate_cards_entail_wit_10_split_goal_2.
  - Goal_apply proof_of_eliminate_cards_entail_wit_10_split_goal_3.
  - Goal_apply proof_of_eliminate_cards_entail_wit_10_split_goal_4.
  - Goal_apply proof_of_eliminate_cards_entail_wit_10_split_goal_5.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_11_split_goal_1 : eliminate_cards_entail_wit_11_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: (split; intros; [lia | apply PreH25; lia]).
Qed.

Lemma proof_of_eliminate_cards_entail_wit_11_split_goal_2 : eliminate_cards_entail_wit_11_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: (apply PreH25; lia).
Qed.

Lemma proof_of_eliminate_cards_entail_wit_11_split_goal_3 : eliminate_cards_entail_wit_11_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: (apply meow_empty_available__main_initialization; intros; apply PreH25; lia).
Qed.

Lemma proof_of_eliminate_cards_entail_wit_11_split_goal_4 : eliminate_cards_entail_wit_11_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: (apply PreH27; lia).
Qed.

Lemma proof_of_eliminate_cards_entail_wit_11_split_goal_5 : eliminate_cards_entail_wit_11_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: assert (Hi : i + 1 = 0) by lia.
  all: rewrite Hi in PreH26.
  all: exact PreH26.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_11 : eliminate_cards_entail_wit_11.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_eliminate_cards_entail_wit_11_split_goal_1.
  - Goal_apply proof_of_eliminate_cards_entail_wit_11_split_goal_2.
  - Goal_apply proof_of_eliminate_cards_entail_wit_11_split_goal_3.
  - Goal_apply proof_of_eliminate_cards_entail_wit_11_split_goal_4.
  - Goal_apply proof_of_eliminate_cards_entail_wit_11_split_goal_5.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_13_split_goal_1 : eliminate_cards_entail_wit_13_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  change (MeowTrace deck n (@nil (list Z)) 0 (MeowBoard tb0 zs n)).
  rewrite (meow_initial_empty_board__main_initialization tb0 zs n) by (auto; lia).
  apply meow_empty_trace__main_initialization.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_13_split_goal_2 : eliminate_cards_entail_wit_13_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  match goal with |- Znth ?q av 0 = _ =>
    pose proof (PreH28 q ltac:(lia)) as Hflag;
    unfold MeowWanted; rewrite (PreH22 q) by lia;
    destruct (Z.eqb q n) eqn:Heq; simpl;
    [apply Z.eqb_eq in Heq; apply (proj2 Hflag); right; exact Heq
    |apply Z.eqb_neq in Heq; apply (proj1 Hflag); lia]
  end.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_13_split_goal_3 : eliminate_cards_entail_wit_13_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  unfold MeowPackages. left. split.
  - apply PreH22. lia.
  - intros s Hs Hneq. rewrite PreH22 by lia. lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_13_split_goal_4 : eliminate_cards_entail_wit_13_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  apply meow_initial_locations__main_initialization; auto; lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_13_split_goal_5 : eliminate_cards_entail_wit_13_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  rewrite (meow_initial_sum__main_initialization n zs) by (auto; lia). lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_13_split_goal_6 : eliminate_cards_entail_wit_13_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: (apply Zlength_nonneg).
Qed.

Lemma proof_of_eliminate_cards_entail_wit_13_split_goal_7 : eliminate_cards_entail_wit_13_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  pose proof (PreH18 0 ltac:(lia)) as Hc.
  assert (Hz : Znth (Znth 0 deck 0) zl 0 = 0) by (apply PreH23; lia).
  rewrite Hz. repeat split; try lia; tauto.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_13_split_goal_8 : eliminate_cards_entail_wit_13_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  pose proof (meow_available_bounded_head__main_initialization n pv nx av h ltac:(lia) PreH26 PreH27). lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_13_split_goal_9 : eliminate_cards_entail_wit_13_split_goal_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  pose proof (meow_available_bounded_head__main_initialization n pv nx av h ltac:(lia) PreH26 PreH27). lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_13 : eliminate_cards_entail_wit_13.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_eliminate_cards_entail_wit_13_split_goal_1.
  - Goal_apply proof_of_eliminate_cards_entail_wit_13_split_goal_2.
  - Goal_apply proof_of_eliminate_cards_entail_wit_13_split_goal_3.
  - Goal_apply proof_of_eliminate_cards_entail_wit_13_split_goal_4.
  - Goal_apply proof_of_eliminate_cards_entail_wit_13_split_goal_5.
  - Goal_apply proof_of_eliminate_cards_entail_wit_13_split_goal_6.
  - Goal_apply proof_of_eliminate_cards_entail_wit_13_split_goal_7.
  - Goal_apply proof_of_eliminate_cards_entail_wit_13_split_goal_8.
  - Goal_apply proof_of_eliminate_cards_entail_wit_13_split_goal_9.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_14_split_goal_1 : eliminate_cards_entail_wit_14_split_goal_1.
Proof. LLM_pre_process ltac:(lia || int_auto). Qed.

Lemma proof_of_eliminate_cards_entail_wit_14_split_goal_2 : eliminate_cards_entail_wit_14_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  pose proof (meow_fresh_next_index__event_search deck n k tb sz lc
    (sublist 0 cnt log) i ltac:(lia) ltac:(lia) (PreH18 i ltac:(lia))
    PreH10 PreH32 PreH19 PreH37 PreH40) as Hfuture.
  rewrite PreH41 in PreH34.
  destruct (meow_full_fresh_normal__event_search n k tb sz lc sp nc
    pv nx av (Znth i deck 0) ltac:(lia) PreH17 ltac:(lia)
    (PreH18 i ltac:(lia)) PreH10 PreH32 PreH40 PreH33 PreH34 PreH36)
    as [Hspempty Hfull].
  apply (meow_second_full__event_search n k tb sz lc sp
    (Znth (i+1) deck 0) inhabitant ltac:(lia) (PreH18 (i+1) ltac:(lia))
    PreH10 PreH32 Hspempty Hfull). assumption.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_14_split_goal_3 : eliminate_cards_entail_wit_14_split_goal_3.
Proof.
  LLM_pre_process ltac:(idtac).
  pose proof (meow_fresh_next_index__event_search deck n k tb sz lc
    (sublist 0 cnt log) i ltac:(lia) ltac:(lia) (PreH18 i ltac:(lia))
    PreH10 PreH32 PreH19 PreH37 PreH40) as Hfuture.
  pose proof (meow_location_bounds__event_search n k tb sz lc
    (Znth (i+1) deck 0) ltac:(lia) (PreH18 (i+1) ltac:(lia)) PreH32). lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_14_split_goal_4 : eliminate_cards_entail_wit_14_split_goal_4.
Proof.
  LLM_pre_process ltac:(idtac).
  pose proof (meow_fresh_next_index__event_search deck n k tb sz lc
    (sublist 0 cnt log) i ltac:(lia) ltac:(lia) (PreH18 i ltac:(lia))
    PreH10 PreH32 PreH19 PreH37 PreH40) as Hfuture.
  pose proof (meow_location_bounds__event_search n k tb sz lc
    (Znth (i+1) deck 0) ltac:(lia) (PreH18 (i+1) ltac:(lia)) PreH32). lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_14_split_goal_5 : eliminate_cards_entail_wit_14_split_goal_5.
Proof.
  LLM_pre_process ltac:(idtac).
  pose proof (meow_fresh_next_index__event_search deck n k tb sz lc
    (sublist 0 cnt log) i ltac:(lia) ltac:(lia) (PreH18 i ltac:(lia))
    PreH10 PreH32 PreH19 PreH37 PreH40) as Hfuture.
  pose proof (PreH18 (i+1) ltac:(lia)). lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_14_split_goal_6 : eliminate_cards_entail_wit_14_split_goal_6.
Proof.
  LLM_pre_process ltac:(idtac).
  pose proof (meow_fresh_next_index__event_search deck n k tb sz lc
    (sublist 0 cnt log) i ltac:(lia) ltac:(lia) (PreH18 i ltac:(lia))
    PreH10 PreH32 PreH19 PreH37 PreH40) as Hfuture.
  pose proof (PreH18 (i+1) ltac:(lia)). lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_14_split_goal_7 : eliminate_cards_entail_wit_14_split_goal_7.
Proof.
  LLM_pre_process ltac:(idtac).
  pose proof (meow_fresh_next_index__event_search deck n k tb sz lc
    (sublist 0 cnt log) i ltac:(lia) ltac:(lia) (PreH18 i ltac:(lia))
    PreH10 PreH32 PreH19 PreH37 PreH40) as Hfuture.
  lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_14_split_goal_8 : eliminate_cards_entail_wit_14_split_goal_8.
Proof.
  LLM_pre_process ltac:(idtac).
  rewrite Znth_replace_Znth_Same by
    (pose proof (PreH18 i ltac:(lia)); lia).
  destruct (PreH39 i ltac:(lia)) as [[Hlo Hhi] Hrest]. exact Hlo.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_14_split_goal_9 : eliminate_cards_entail_wit_14_split_goal_9.
Proof.
  LLM_pre_process ltac:(idtac).
  rewrite PreH41 in PreH34.
  destruct (meow_full_fresh_normal__event_search n k tb sz lc sp nc
    pv nx av (Znth i deck 0) ltac:(lia) PreH17 ltac:(lia)
    (PreH18 i ltac:(lia)) PreH10 PreH32 PreH40 PreH33 PreH34 PreH36)
    as [Hspempty Hfull].
  apply Hfull; lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_14_split_goal_10 : eliminate_cards_entail_wit_14_split_goal_10.
Proof.
  LLM_pre_process ltac:(idtac).
  rewrite PreH41 in PreH34.
  destruct (meow_full_fresh_normal__event_search n k tb sz lc sp nc
    pv nx av (Znth i deck 0) ltac:(lia) PreH17 ltac:(lia)
    (PreH18 i ltac:(lia)) PreH10 PreH32 PreH40 PreH33 PreH34 PreH36)
    as [Hspempty Hfull].
  exact Hspempty.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_14_split_goal_11 : eliminate_cards_entail_wit_14_split_goal_11.
Proof.
  LLM_pre_process ltac:(idtac).
  apply (meow_next_table_advance__event_search deck i k nc no
    ltac:(lia) (PreH18 i ltac:(lia)) ltac:(lia) PreH38 (PreH39 i ltac:(lia))).
Qed.

Lemma proof_of_eliminate_cards_entail_wit_14_split_goal_12 : eliminate_cards_entail_wit_14_split_goal_12.
Proof.
  LLM_pre_process ltac:(idtac).
  rewrite PreH41 in PreH34.
  destruct (meow_full_fresh_normal__event_search n k tb sz lc sp nc
    pv nx av (Znth i deck 0) ltac:(lia) PreH17 ltac:(lia)
    (PreH18 i ltac:(lia)) PreH10 PreH32 PreH40 PreH33 PreH34 PreH36)
    as [Hspempty Hfull].
  left. split; [exact Hspempty|].
  intros s Hs Hne. rewrite (Hfull s Hs Hne). lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_14_split_goal_13 : eliminate_cards_entail_wit_14_split_goal_13.
Proof.
  LLM_pre_process ltac:(idtac).
  rewrite Zlength_replace_Znth. exact PreH3.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_14 : eliminate_cards_entail_wit_14.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_eliminate_cards_entail_wit_14_split_goal_1.
  - Goal_apply proof_of_eliminate_cards_entail_wit_14_split_goal_2.
  - Goal_apply proof_of_eliminate_cards_entail_wit_14_split_goal_3.
  - Goal_apply proof_of_eliminate_cards_entail_wit_14_split_goal_4.
  - Goal_apply proof_of_eliminate_cards_entail_wit_14_split_goal_5.
  - Goal_apply proof_of_eliminate_cards_entail_wit_14_split_goal_6.
  - Goal_apply proof_of_eliminate_cards_entail_wit_14_split_goal_7.
  - Goal_apply proof_of_eliminate_cards_entail_wit_14_split_goal_8.
  - Goal_apply proof_of_eliminate_cards_entail_wit_14_split_goal_9.
  - Goal_apply proof_of_eliminate_cards_entail_wit_14_split_goal_10.
  - Goal_apply proof_of_eliminate_cards_entail_wit_14_split_goal_11.
  - Goal_apply proof_of_eliminate_cards_entail_wit_14_split_goal_12.
  - Goal_apply proof_of_eliminate_cards_entail_wit_14_split_goal_13.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_15_1_split_goal_1 : eliminate_cards_entail_wit_15_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (Z.eq_dec q event) as [Heq | Hneq].
  - subst q. split; [exact PreH2 | left; exact PreH1].
  - apply PreH58. lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_15_1_split_goal_2 : eliminate_cards_entail_wit_15_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  destruct (meow_event_advance_bound__event_search deck n k tb sz lc
    (sublist 0 cnt log) i color nc event ltac:(lia) ltac:(lia) ltac:(lia)
    (eq_sym PreH42) PreH11 PreH34 PreH20 PreH39 PreH46 PreH40
    ltac:(lia) PreH2) as [Hadvance Hfuture].
  apply (meow_second_full__event_search n k tb sz lc sp
    (Znth (event+1) deck 0) inhabitant ltac:(lia)
    (PreH19 (event+1) ltac:(lia)) PreH11 PreH34 PreH48).
  - intros s Hs Hne. apply PreH49. tauto.
  - assumption.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_15_1_split_goal_3 : eliminate_cards_entail_wit_15_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(idtac).
  destruct (meow_event_advance_bound__event_search deck n k tb sz lc
    (sublist 0 cnt log) i color nc event ltac:(lia) ltac:(lia) ltac:(lia)
    (eq_sym PreH42) PreH11 PreH34 PreH20 PreH39 PreH46 PreH40
    ltac:(lia) PreH2) as [Hadvance Hfuture].
  pose proof (meow_location_bounds__event_search n k tb sz lc
    (Znth (event+1) deck 0) ltac:(lia) (PreH19 (event+1) ltac:(lia)) PreH34). lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_15_1_split_goal_4 : eliminate_cards_entail_wit_15_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(idtac).
  destruct (meow_event_advance_bound__event_search deck n k tb sz lc
    (sublist 0 cnt log) i color nc event ltac:(lia) ltac:(lia) ltac:(lia)
    (eq_sym PreH42) PreH11 PreH34 PreH20 PreH39 PreH46 PreH40
    ltac:(lia) PreH2) as [Hadvance Hfuture].
  pose proof (meow_location_bounds__event_search n k tb sz lc
    (Znth (event+1) deck 0) ltac:(lia) (PreH19 (event+1) ltac:(lia)) PreH34). lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_15_1_split_goal_5 : eliminate_cards_entail_wit_15_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(idtac).
  destruct (meow_event_advance_bound__event_search deck n k tb sz lc
    (sublist 0 cnt log) i color nc event ltac:(lia) ltac:(lia) ltac:(lia)
    (eq_sym PreH42) PreH11 PreH34 PreH20 PreH39 PreH46 PreH40
    ltac:(lia) PreH2) as [Hadvance Hfuture].
  pose proof (PreH19 (event+1) ltac:(lia)). lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_15_1_split_goal_6 : eliminate_cards_entail_wit_15_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(idtac).
  destruct (meow_event_advance_bound__event_search deck n k tb sz lc
    (sublist 0 cnt log) i color nc event ltac:(lia) ltac:(lia) ltac:(lia)
    (eq_sym PreH42) PreH11 PreH34 PreH20 PreH39 PreH46 PreH40
    ltac:(lia) PreH2) as [Hadvance Hfuture].
  pose proof (PreH19 (event+1) ltac:(lia)). lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_15_1_split_goal_7 : eliminate_cards_entail_wit_15_1_split_goal_7.
Proof.
  LLM_pre_process ltac:(idtac).
  destruct (meow_event_advance_bound__event_search deck n k tb sz lc
    (sublist 0 cnt log) i color nc event ltac:(lia) ltac:(lia) ltac:(lia)
    (eq_sym PreH42) PreH11 PreH34 PreH20 PreH39 PreH46 PreH40
    ltac:(lia) PreH2) as [Hadvance Hfuture].
  lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_15_1_split_goal_8 : eliminate_cards_entail_wit_15_1_split_goal_8.
Proof.
  LLM_pre_process ltac:(idtac).
  destruct (meow_event_advance_bound__event_search deck n k tb sz lc
    (sublist 0 cnt log) i color nc event ltac:(lia) ltac:(lia) ltac:(lia)
    (eq_sym PreH42) PreH11 PreH34 PreH20 PreH39 PreH46 PreH40
    ltac:(lia) PreH2) as [Hadvance Hfuture].
  lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_15_1 : eliminate_cards_entail_wit_15_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_eliminate_cards_entail_wit_15_1_split_goal_1.
  - Goal_apply proof_of_eliminate_cards_entail_wit_15_1_split_goal_2.
  - Goal_apply proof_of_eliminate_cards_entail_wit_15_1_split_goal_3.
  - Goal_apply proof_of_eliminate_cards_entail_wit_15_1_split_goal_4.
  - Goal_apply proof_of_eliminate_cards_entail_wit_15_1_split_goal_5.
  - Goal_apply proof_of_eliminate_cards_entail_wit_15_1_split_goal_6.
  - Goal_apply proof_of_eliminate_cards_entail_wit_15_1_split_goal_7.
  - Goal_apply proof_of_eliminate_cards_entail_wit_15_1_split_goal_8.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_15_2_split_goal_1 : eliminate_cards_entail_wit_15_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  destruct (meow_event_advance_bound__event_search deck n k tb sz lc
    (sublist 0 cnt log) i color nc event ltac:(lia) ltac:(lia) ltac:(lia)
    (eq_sym PreH43) PreH12 PreH35 PreH21 PreH40 PreH47 PreH41
    ltac:(lia) PreH3) as [Hadvance Hfuture].
  apply (meow_second_full__event_search n k tb sz lc sp
    (Znth (event+1) deck 0) inhabitant ltac:(lia)
    (PreH20 (event+1) ltac:(lia)) PreH12 PreH35 PreH49).
  - intros s Hs Hne. apply PreH50. tauto.
  - assumption.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_15_2_split_goal_2 : eliminate_cards_entail_wit_15_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  destruct (meow_event_advance_bound__event_search deck n k tb sz lc
    (sublist 0 cnt log) i color nc event ltac:(lia) ltac:(lia) ltac:(lia)
    (eq_sym PreH43) PreH12 PreH35 PreH21 PreH40 PreH47 PreH41
    ltac:(lia) PreH3) as [Hadvance Hfuture].
  pose proof (meow_location_bounds__event_search n k tb sz lc
    (Znth (event+1) deck 0) ltac:(lia) (PreH20 (event+1) ltac:(lia)) PreH35). lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_15_2_split_goal_3 : eliminate_cards_entail_wit_15_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(idtac).
  destruct (meow_event_advance_bound__event_search deck n k tb sz lc
    (sublist 0 cnt log) i color nc event ltac:(lia) ltac:(lia) ltac:(lia)
    (eq_sym PreH43) PreH12 PreH35 PreH21 PreH40 PreH47 PreH41
    ltac:(lia) PreH3) as [Hadvance Hfuture].
  pose proof (meow_location_bounds__event_search n k tb sz lc
    (Znth (event+1) deck 0) ltac:(lia) (PreH20 (event+1) ltac:(lia)) PreH35). lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_15_2_split_goal_4 : eliminate_cards_entail_wit_15_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(idtac).
  destruct (meow_event_advance_bound__event_search deck n k tb sz lc
    (sublist 0 cnt log) i color nc event ltac:(lia) ltac:(lia) ltac:(lia)
    (eq_sym PreH43) PreH12 PreH35 PreH21 PreH40 PreH47 PreH41
    ltac:(lia) PreH3) as [Hadvance Hfuture].
  pose proof (PreH20 (event+1) ltac:(lia)). lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_15_2_split_goal_5 : eliminate_cards_entail_wit_15_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(idtac).
  destruct (meow_event_advance_bound__event_search deck n k tb sz lc
    (sublist 0 cnt log) i color nc event ltac:(lia) ltac:(lia) ltac:(lia)
    (eq_sym PreH43) PreH12 PreH35 PreH21 PreH40 PreH47 PreH41
    ltac:(lia) PreH3) as [Hadvance Hfuture].
  pose proof (PreH20 (event+1) ltac:(lia)). lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_15_2_split_goal_6 : eliminate_cards_entail_wit_15_2_split_goal_6.
Proof.
  LLM_pre_process ltac:(idtac).
  destruct (meow_event_advance_bound__event_search deck n k tb sz lc
    (sublist 0 cnt log) i color nc event ltac:(lia) ltac:(lia) ltac:(lia)
    (eq_sym PreH43) PreH12 PreH35 PreH21 PreH40 PreH47 PreH41
    ltac:(lia) PreH3) as [Hadvance Hfuture].
  lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_15_2_split_goal_7 : eliminate_cards_entail_wit_15_2_split_goal_7.
Proof.
  LLM_pre_process ltac:(idtac).
  destruct (meow_event_advance_bound__event_search deck n k tb sz lc
    (sublist 0 cnt log) i color nc event ltac:(lia) ltac:(lia) ltac:(lia)
    (eq_sym PreH43) PreH12 PreH35 PreH21 PreH40 PreH47 PreH41
    ltac:(lia) PreH3) as [Hadvance Hfuture].
  lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_15_2 : eliminate_cards_entail_wit_15_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_eliminate_cards_entail_wit_15_2_split_goal_1.
  - Goal_apply proof_of_eliminate_cards_entail_wit_15_2_split_goal_2.
  - Goal_apply proof_of_eliminate_cards_entail_wit_15_2_split_goal_3.
  - Goal_apply proof_of_eliminate_cards_entail_wit_15_2_split_goal_4.
  - Goal_apply proof_of_eliminate_cards_entail_wit_15_2_split_goal_5.
  - Goal_apply proof_of_eliminate_cards_entail_wit_15_2_split_goal_6.
  - Goal_apply proof_of_eliminate_cards_entail_wit_15_2_split_goal_7.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_1_split_goal_1 : eliminate_cards_entail_wit_16_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  apply (meow_next_advance__ordinary_transitions deck i k nc no).
  - lia.
  - apply PreH35. lia.
  - lia.
  - exact PreH55.
  - apply PreH56. lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_1_split_goal_2 : eliminate_cards_entail_wit_16_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (PreH43 PreH18) as [[[Hcolor Hs0] Hsn] Hbounds].
  pose proof (Hbounds PreH57) as Hsize. pose proof (proj1 PreH6) as Htblen.
  rewrite (Znth_indep tb (Znth (Znth i deck 0) lc 0) inhabitant (@nil Z) ltac:(lia)) in PreH17.
  destruct (meow_pop_locations__ordinary_transitions n k tb sz lc
    (Znth (Znth i deck 0) lc 0) (Znth i deck 0) sz1 tb1 lc1
    ltac:(lia) ltac:(lia) Hcolor ltac:(lia) PreH1 PreH49 ltac:(lia) PreH17 PreH15)
    as [Hszout [Htbout [_ Hlocnew]]].
  pose proof (meow_buffer_capacity__ordinary_transitions n k tb sz lc cnt i m
    ltac:(lia) ltac:(lia) PreH49 PreH18 PreH32 PreH48) as Hcap.
  pose proof (proj1 PreH7) as Hloglen.
  eapply (meow_trace_push__ordinary_transitions deck n log cnt i
    (MeowBoard tb sz n) (Znth (Znth i deck 0) lc 0) (MeowBoard tb1 sz1 n)).
  - lia.
  - lia.
  - lia.
  - apply meow_board_length__ordinary_transitions. lia.
  - exact PreH54.
  - rewrite Hszout,Htbout. apply meow_pop_board__ordinary_transitions; try assumption; lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_1_split_goal_3 : eliminate_cards_entail_wit_16_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH43 PreH18) as Hwhere.
  eapply (meow_push_wanted_flags__proof_refresh n sp sz tb lc av _ _ sz1 tb1 lc1); eauto; lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_1_split_goal_4 : eliminate_cards_entail_wit_16_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH43 PreH18) as Hwhere.
  eapply meow_flags_outside__ordinary_transitions with (n := n); eauto; lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_1_split_goal_5 : eliminate_cards_entail_wit_16_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (PreH43 PreH18) as [[[Hcolor Hs0] Hsn] Hbounds].
  pose proof (Hbounds PreH57) as Hsize. pose proof (proj1 PreH6) as Htblen.
  rewrite (Znth_indep tb (Znth (Znth i deck 0) lc 0) inhabitant (@nil Z) ltac:(lia)) in PreH17.
  eapply (meow_packages_pop__ordinary_transitions deck i n k tb sz lc
    sp nc (Znth i deck 0) (Znth (Znth i deck 0) lc 0) (Znth i no 0) sz1 tb1 lc1);
    try eassumption; try lia; reflexivity.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_1_split_goal_6 : eliminate_cards_entail_wit_16_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (PreH43 PreH18) as [[[Hcolor Hs0] Hsn] Hbounds].
  pose proof (Hbounds PreH57) as Hsize.
  pose proof (proj1 PreH6) as Htblen.
  rewrite (Znth_indep tb (Znth (Znth i deck 0) lc 0) inhabitant (@nil Z) ltac:(lia)) in PreH17.
  destruct (meow_pop_locations__ordinary_transitions n k tb sz lc
    (Znth (Znth i deck 0) lc 0) (Znth i deck 0) sz1 tb1 lc1
    ltac:(lia) ltac:(lia) Hcolor ltac:(lia) PreH1 PreH49 ltac:(lia) PreH17 PreH15)
    as [_ [_ [_ Hlocnew]]]. exact Hlocnew.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_1_split_goal_7 : eliminate_cards_entail_wit_16_1_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (PreH43 PreH18) as [[[Hcolor Hs0] Hsn] Hbounds].
  destruct PreH15 as [[Hp [Ht [Hsz [Htb Hlc]]]]|[Ha [Hsz [Htb Hlc]]]];
    rewrite Hsz; rewrite meow_sum_active_replace__ordinary_transitions by lia; lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_1_split_goal_8 : eliminate_cards_entail_wit_16_1_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (meow_buffer_capacity__ordinary_transitions n k tb sz lc cnt i m
    ltac:(lia) ltac:(lia) PreH49 PreH18 PreH32 PreH48) as Hcap.
  pose proof (proj1 PreH14). lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_1_split_goal_9 : eliminate_cards_entail_wit_16_1_split_goal_9.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (meow_buffer_capacity__ordinary_transitions n k tb sz lc cnt i m
    ltac:(lia) ltac:(lia) PreH49 PreH18 PreH32 PreH48). lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_1_split_goal_10 : eliminate_cards_entail_wit_16_1_split_goal_10.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hlocnew:MeowLocations n k tb1 sz1 lc1).
  { eapply (proof_of_eliminate_cards_entail_wit_16_1_split_goal_6 deck n m k sz lc av pv nx tb log nc no sp h cnt i sz1 tb1 lc1 pv1 nx1 h1); eassumption. }
  assert (Hfuture:i+1<m) by assumption. pose proof (PreH35 (i+1) ltac:(lia)) as Hcolor.
  destruct (meow_location_bounds__ordinary_transitions n k tb1 sz1 lc1
    (Znth (i+1) deck 0) ltac:(lia) Hlocnew Hcolor) as [Hwhere Hsize].
  split; [tauto|]. intro Hnz. specialize (Hsize Hnz). repeat split; lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_1_split_goal_11 : eliminate_cards_entail_wit_16_1_split_goal_11.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (PreH43 PreH18) as [[[Hcolor Hs0] Hsn] Hbounds].
  pose proof (meow_updated_flags_head__ordinary_transitions n av
    (Znth (Znth i deck 0) lc 0)
    (MeowWanted (Znth (Znth i deck 0) lc 0) sp sz1) pv1 nx1 h1
    ltac:(lia) ltac:(lia) PreH5 PreH52 PreH16). lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_1_split_goal_12 : eliminate_cards_entail_wit_16_1_split_goal_12.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (PreH43 PreH18) as [[[Hcolor Hs0] Hsn] Hbounds].
  pose proof (meow_updated_flags_head__ordinary_transitions n av
    (Znth (Znth i deck 0) lc 0)
    (MeowWanted (Znth (Znth i deck 0) lc 0) sp sz1) pv1 nx1 h1
    ltac:(lia) ltac:(lia) PreH5 PreH52 PreH16). lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_1_split_goal_13 : eliminate_cards_entail_wit_16_1_split_goal_13.
Proof. LLM_pre_process ltac:(lia). rewrite Zlength_replace_Znth. assumption. Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_1 : eliminate_cards_entail_wit_16_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_1_split_goal_1.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_1_split_goal_2.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_1_split_goal_3.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_1_split_goal_4.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_1_split_goal_5.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_1_split_goal_6.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_1_split_goal_7.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_1_split_goal_8.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_1_split_goal_9.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_1_split_goal_10.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_1_split_goal_11.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_1_split_goal_12.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_1_split_goal_13.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_2_split_goal_1 : eliminate_cards_entail_wit_16_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  apply (meow_next_advance__ordinary_transitions deck i k nc no).
  - lia.
  - apply PreH35. lia.
  - lia.
  - exact PreH55.
  - apply PreH56. lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_2_split_goal_2 : eliminate_cards_entail_wit_16_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (PreH43 PreH18) as [[[Hcolor Hs0] Hsn] Hbounds].
  pose proof (proj1 PreH6) as Htblen.
  rewrite (Znth_indep tb (Znth (Znth i deck 0) lc 0) inhabitant (@nil Z) ltac:(lia)) in PreH17.
  destruct (meow_bottom_event__ordinary_transitions deck i n k tb sz lc
    sp nc (Znth i deck 0) (Znth (Znth i deck 0) lc 0)
    ltac:(lia) Hcolor eq_refl ltac:(lia) ltac:(lia) eq_refl PreH49 PreH50 PreH55 PreH17)
    as [Hempty [Hdistinct [Hsize Hbottom]]].
  pose proof (meow_buffer_capacity__ordinary_transitions n k tb sz lc cnt i m
    ltac:(lia) ltac:(lia) PreH49 PreH18 PreH32 PreH48) as Hcap.
  pose proof (proj1 PreH7) as Hloglen.
  eapply (meow_trace_bottom__ordinary_transitions deck i n k tb sz lc sp
    (Znth i deck 0) (Znth (Znth i deck 0) lc 0) sz1 tb1 lc1 log cnt); eauto; lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_2_split_goal_3 : eliminate_cards_entail_wit_16_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH43 PreH18) as Hwhere.
  destruct (Z.eq_dec q sp) as [Heq | Hneq].
  - subst q. rewrite Znth_replace_Znth_Same by (repeat rewrite Zlength_replace_Znth; lia).
    unfold MeowWanted. rewrite Z.eqb_refl. reflexivity.
  - rewrite Znth_replace_Znth_Diff by (repeat rewrite Zlength_replace_Znth; lia).
    destruct (Z.eq_dec q (Znth (Znth i deck 0) lc 0)) as [Heq | Hneq2].
    + subst q. rewrite Znth_replace_Znth_Same by lia. reflexivity.
    + rewrite Znth_replace_Znth_Diff by lia.
      rewrite PreH53 by lia.
      pose proof (proj1 PreH15) as Hsize. rewrite Hsize.
      unfold MeowWanted. rewrite Znth_replace_Znth_Diff by lia. reflexivity.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_2_split_goal_4 : eliminate_cards_entail_wit_16_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH43 PreH18) as Hwhere.
  rewrite Znth_replace_Znth_Diff by (repeat rewrite Zlength_replace_Znth; lia).
  eapply meow_flags_outside__ordinary_transitions with (n := n); eauto; lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_2_split_goal_5 : eliminate_cards_entail_wit_16_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (PreH43 PreH18) as [[[Hcolor Hs0] Hsn] Hbounds].
  pose proof (proj1 PreH6) as Htblen.
  rewrite (Znth_indep tb (Znth (Znth i deck 0) lc 0) inhabitant (@nil Z) ltac:(lia)) in PreH17.
  eapply (meow_packages_bottom__ordinary_transitions deck i n k tb sz lc
    sp nc (Znth i deck 0) (Znth (Znth i deck 0) lc 0) sz1 tb1 lc1
    (replace_Znth (Znth i deck 0) (Znth i no 0) nc));
    try eassumption; try lia; reflexivity.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_2_split_goal_6 : eliminate_cards_entail_wit_16_2_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (PreH43 PreH18) as [[[Hcolor Hs0] Hsn] Hbounds].
  pose proof (proj1 PreH6) as Htblen.
  rewrite (Znth_indep tb (Znth (Znth i deck 0) lc 0) inhabitant (@nil Z) ltac:(lia)) in PreH17.
  destruct (meow_bottom_event__ordinary_transitions deck i n k tb sz lc
    sp nc (Znth i deck 0) (Znth (Znth i deck 0) lc 0)
    ltac:(lia) Hcolor eq_refl ltac:(lia) ltac:(lia) eq_refl PreH49 PreH50 PreH55 PreH17)
    as [Hempty [Hdistinct [Hsize Hbottom]]].
  eapply (meow_bottom_locations__ordinary_transitions n k tb sz lc
    (Znth (Znth i deck 0) lc 0) sp (Znth i deck 0) sz1 tb1 lc1); eauto; lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_2_split_goal_7 : eliminate_cards_entail_wit_16_2_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (PreH43 PreH18) as [[[Hcolor Hs0] Hsn] Hbounds].
  destruct PreH15 as [Hsz Hrest]. rewrite Hsz.
  rewrite meow_sum_active_replace__ordinary_transitions by lia. lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_2_split_goal_8 : eliminate_cards_entail_wit_16_2_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (meow_buffer_capacity__ordinary_transitions n k tb sz lc cnt i m
    ltac:(lia) ltac:(lia) PreH49 PreH18 PreH32 PreH48) as Hcap.
  pose proof (proj1 PreH14). lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_2_split_goal_9 : eliminate_cards_entail_wit_16_2_split_goal_9.
Proof.
  LLM_pre_process ltac:(lia).
  exact (meow_buffer_capacity__ordinary_transitions n k tb sz lc cnt i m
    ltac:(lia) ltac:(lia) PreH49 PreH18 PreH32 PreH48).
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_2_split_goal_10 : eliminate_cards_entail_wit_16_2_split_goal_10.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hlocnew:MeowLocations n k tb1 sz1 lc1).
  { eapply (proof_of_eliminate_cards_entail_wit_16_2_split_goal_6 deck n m k sz lc av pv nx tb log nc no sp h cnt i sz1 tb1 lc1 pv1 nx1 h1); eassumption. }
  assert (Hfuture:i+1<m) by assumption. pose proof (PreH35 (i+1) ltac:(lia)) as Hcolor.
  destruct (meow_location_bounds__ordinary_transitions n k tb1 sz1 lc1
    (Znth (i+1) deck 0) ltac:(lia) Hlocnew Hcolor) as [Hwhere Hsize].
  split; [tauto|]. intro Hnz. specialize (Hsize Hnz). repeat split; lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_2_split_goal_11 : eliminate_cards_entail_wit_16_2_split_goal_11.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (PreH43 PreH18) as [[[Hcolor Hs0] Hsn] Hbounds].
  assert (Hout: forall q, n<q<=300 ->
    Znth q (replace_Znth (Znth (Znth i deck 0) lc 0)
      (MeowWanted (Znth (Znth i deck 0) lc 0) sp sz1) av) 0=0).
  { eapply meow_flags_outside__ordinary_transitions; eauto; lia. }
  pose proof (meow_updated_flags_head__ordinary_transitions n
    (replace_Znth (Znth (Znth i deck 0) lc 0)
      (MeowWanted (Znth (Znth i deck 0) lc 0) sp sz1) av) sp 0 pv1 nx1 h1
    ltac:(lia) ltac:(lia) ltac:(rewrite Zlength_replace_Znth; lia) Hout PreH16). lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_2_split_goal_12 : eliminate_cards_entail_wit_16_2_split_goal_12.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (PreH43 PreH18) as [[[Hcolor Hs0] Hsn] Hbounds].
  assert (Hout: forall q, n<q<=300 ->
    Znth q (replace_Znth (Znth (Znth i deck 0) lc 0)
      (MeowWanted (Znth (Znth i deck 0) lc 0) sp sz1) av) 0=0).
  { eapply meow_flags_outside__ordinary_transitions; eauto; lia. }
  pose proof (meow_updated_flags_head__ordinary_transitions n
    (replace_Znth (Znth (Znth i deck 0) lc 0)
      (MeowWanted (Znth (Znth i deck 0) lc 0) sp sz1) av) sp 0 pv1 nx1 h1
    ltac:(lia) ltac:(lia) ltac:(rewrite Zlength_replace_Znth; lia) Hout PreH16). lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_2_split_goal_13 : eliminate_cards_entail_wit_16_2_split_goal_13.
Proof. LLM_pre_process ltac:(lia). rewrite Zlength_replace_Znth. assumption. Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_2 : eliminate_cards_entail_wit_16_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_2_split_goal_1.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_2_split_goal_2.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_2_split_goal_3.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_2_split_goal_4.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_2_split_goal_5.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_2_split_goal_6.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_2_split_goal_7.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_2_split_goal_8.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_2_split_goal_9.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_2_split_goal_10.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_2_split_goal_11.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_2_split_goal_12.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_2_split_goal_13.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_3_split_goal_1 : eliminate_cards_entail_wit_16_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  apply (meow_next_advance__ordinary_transitions deck i k nc no).
  - lia.
  - apply PreH34. lia.
  - lia.
  - exact PreH54.
  - apply PreH55. lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_3_split_goal_2 : eliminate_cards_entail_wit_16_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH34 i ltac:(lia)) as Hcolor.
  pose proof (meow_head_flag__ordinary_transitions pv nx av h PreH50 PreH57) as Hflag.
  rewrite PreH52 in Hflag by lia. unfold MeowWanted in Hflag.
  destruct (negb (Z.eqb h sp) && Z.ltb (Znth h sz 0) 2)%bool eqn:Hwanted;
    [|discriminate].
  apply andb_true_iff in Hwanted as [_ Hcap]. apply Z.ltb_lt in Hcap.
  destruct (meow_append_locations__ordinary_transitions n k tb sz lc
    h (Znth i deck 0) sz1 tb1 lc1 ltac:(lia) ltac:(lia) Hcolor ltac:(lia)
    PreH1 PreH6 PreH48 PreH56 ltac:(lia) PreH15) as [Hszout [Htbout [_ Hlocnew]]].
  pose proof (meow_buffer_capacity__ordinary_transitions n k tb sz lc cnt i m
    ltac:(lia) ltac:(lia) PreH48 PreH17 PreH31 PreH47) as Hbuf.
  pose proof (proj1 PreH7) as Hloglen.
  eapply (meow_trace_push__ordinary_transitions deck n log cnt i
    (MeowBoard tb sz n) h (MeowBoard tb1 sz1 n)).
  - lia.
  - lia.
  - lia.
  - apply meow_board_length__ordinary_transitions. lia.
  - exact PreH53.
  - rewrite Hszout,Htbout. eapply meow_append_board__ordinary_transitions; eauto; lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_3_split_goal_3 : eliminate_cards_entail_wit_16_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  eapply (meow_push_wanted_flags__proof_refresh n sp sz tb lc av _ _ sz1 tb1 lc1); eauto; lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_3_split_goal_4 : eliminate_cards_entail_wit_16_3_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  eapply meow_flags_outside__ordinary_transitions with (n := n); eauto; lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_3_split_goal_5 : eliminate_cards_entail_wit_16_3_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH34 i ltac:(lia)) as Hcolor.
  pose proof (meow_head_flag__ordinary_transitions pv nx av h PreH50 PreH57) as Hflag.
  rewrite PreH52 in Hflag by lia. unfold MeowWanted in Hflag.
  destruct (negb (Z.eqb h sp) && Z.ltb (Znth h sz 0) 2)%bool eqn:Hwanted;
    [|discriminate].
  apply andb_true_iff in Hwanted as [Hdifferent Hcap].
  apply negb_true_iff in Hdifferent. apply Z.eqb_neq in Hdifferent. apply Z.ltb_lt in Hcap.
  eapply (meow_packages_append__ordinary_transitions n k tb sz lc sp nc
    (Znth i deck 0) h (Znth i no 0) sz1 tb1 lc1); try eassumption; lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_3_split_goal_6 : eliminate_cards_entail_wit_16_3_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH34 i ltac:(lia)) as Hcolor.
  pose proof (meow_head_flag__ordinary_transitions pv nx av h PreH50 PreH57) as Hflag.
  rewrite PreH52 in Hflag by lia. unfold MeowWanted in Hflag.
  destruct (negb (Z.eqb h sp) && Z.ltb (Znth h sz 0) 2)%bool eqn:Hwanted;
    [|discriminate].
  apply andb_true_iff in Hwanted as [_ Hcap]. apply Z.ltb_lt in Hcap.
  destruct (meow_append_locations__ordinary_transitions n k tb sz lc
    h (Znth i deck 0) sz1 tb1 lc1 ltac:(lia) ltac:(lia) Hcolor ltac:(lia)
    PreH1 PreH6 PreH48 PreH56 ltac:(lia) PreH15) as [_ [_ [_ Hlocnew]]].
  exact Hlocnew.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_3_split_goal_7 : eliminate_cards_entail_wit_16_3_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia).
  destruct PreH15 as [[Hp [Ht [Hsz [Htb Hlc]]]]|[Ha [Hsz [Htb Hlc]]]];
    rewrite Hsz; rewrite meow_sum_active_replace__ordinary_transitions by lia; lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_3_split_goal_8 : eliminate_cards_entail_wit_16_3_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (meow_buffer_capacity__ordinary_transitions n k tb sz lc cnt i m
    ltac:(lia) ltac:(lia) PreH48 PreH17 PreH31 PreH47) as Hcap.
  pose proof (proj1 PreH14). lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_3_split_goal_9 : eliminate_cards_entail_wit_16_3_split_goal_9.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (meow_buffer_capacity__ordinary_transitions n k tb sz lc cnt i m
    ltac:(lia) ltac:(lia) PreH48 PreH17 PreH31 PreH47). lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_3_split_goal_10 : eliminate_cards_entail_wit_16_3_split_goal_10.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hlocnew:MeowLocations n k tb1 sz1 lc1).
  { eapply (proof_of_eliminate_cards_entail_wit_16_3_split_goal_6 deck n m k sz lc av pv nx tb log nc no sp h cnt i sz1 tb1 lc1 pv1 nx1 h1); eassumption. }
  assert (Hfuture:i+1<m) by assumption. pose proof (PreH34 (i+1) ltac:(lia)) as Hcolor.
  destruct (meow_location_bounds__ordinary_transitions n k tb1 sz1 lc1
    (Znth (i+1) deck 0) ltac:(lia) Hlocnew Hcolor) as [Hwhere Hsize].
  split; [tauto|]. intro Hnz. specialize (Hsize Hnz). repeat split; lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_3_split_goal_11 : eliminate_cards_entail_wit_16_3_split_goal_11.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (meow_updated_flags_head__ordinary_transitions n av h
    (MeowWanted h sp sz1) pv1 nx1 h1
    ltac:(lia) ltac:(lia) PreH5 PreH51 PreH16). lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_3_split_goal_12 : eliminate_cards_entail_wit_16_3_split_goal_12.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (meow_updated_flags_head__ordinary_transitions n av h
    (MeowWanted h sp sz1) pv1 nx1 h1
    ltac:(lia) ltac:(lia) PreH5 PreH51 PreH16). lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_3_split_goal_13 : eliminate_cards_entail_wit_16_3_split_goal_13.
Proof. LLM_pre_process ltac:(lia). rewrite Zlength_replace_Znth. assumption. Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_3 : eliminate_cards_entail_wit_16_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_3_split_goal_1.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_3_split_goal_2.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_3_split_goal_3.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_3_split_goal_4.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_3_split_goal_5.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_3_split_goal_6.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_3_split_goal_7.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_3_split_goal_8.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_3_split_goal_9.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_3_split_goal_10.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_3_split_goal_11.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_3_split_goal_12.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_3_split_goal_13.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_4_split_goal_1 : eliminate_cards_entail_wit_16_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Ht : 1 <= sp <= n) by lia.
  assert (Hcap : Znth sp sz 0 < 3).
  { lia. }
  assert (Hsum : 0 <= ListLib.sum (sublist 1 (n+1) sz)).
  { apply meow_active_nonnegative__exceptional_transitions; [lia|].
    intros q Hq. pose proof (proj1 (proj2 PreH50) q Hq). lia. }
  pose proof (proj1 PreH7) as Llog.
  exact (meow_exceptional_push_trace__exceptional_transitions
    deck n k tb sz lc sp color sz1 tb1 lc1 log cnt i
    ltac:(lia) PreH1 PreH6 PreH50 Ht ltac:(lia) PreH62 Hcap
    PreH15 ltac:(lia) ltac:(lia) PreH58 PreH55).
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_4_split_goal_2 : eliminate_cards_entail_wit_16_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (meow_fresh_update__exceptional_transitions n k tb sz lc
    sp color sz1 tb1 lc1 PreH50 ltac:(lia) ltac:(lia)
    PreH62 PreH15) as [Hsz _]. subst sz1.
  rename q into q. rename H into Hq.
  repeat rewrite meow_read_replace__exceptional_transitions by
    (repeat rewrite Zlength_replace_Znth; lia).
  destruct (Z.eq_dec q sp) as [->|Hne]; [reflexivity|].
  rewrite PreH54 by assumption.
  unfold MeowWanted. rewrite Znth_replace_Znth_Diff by lia. reflexivity.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_4_split_goal_3 : eliminate_cards_entail_wit_16_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rename q into q. rename H into Hq.
  repeat rewrite Znth_replace_Znth_Diff by (repeat rewrite Zlength_replace_Znth; lia).
  apply PreH53. exact Hq.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_4_split_goal_4 : eliminate_cards_entail_wit_16_4_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hfull : forall q, 1 <= q <= n -> q<>sp -> Znth q sz 0=2).
  { intros q Hq Hne. apply PreH65. tauto. }
  assert (Hmin : forall q, 1 <= q <= n -> q<>sp ->
    event <= Znth (Znth 0 (Znth q tb (@nil Z)) 0) nc 0).
  { exact (meow_event_first_deadlines__exceptional_transitions
      n k tb sz lc sp deck (i+1) event color nc
      PreH50 ltac:(lia) PreH64 Hfull PreH56 ltac:(lia) PreH74). }
  assert (Hce : Znth color nc 0 = event).
  { exact (meow_next_identify__exceptional_transitions deck (i+1) color
      (Znth color nc 0) event (PreH56 color ltac:(lia)) ltac:(lia) PreH17 PreH67). }
  assert (Hstrict : forall q, 1<=q<=n -> q<>sp ->
    Znth color nc 0 < Znth (Znth 0 (Znth q tb (@nil Z)) 0) nc 0).
  { intros q Hq Hne. rewrite Hce.
    exact (meow_fresh_bottom_deadline__exceptional_transitions
      n k tb sz lc sp deck (i+1) event color nc
      PreH50 ltac:(lia) PreH62 Hfull PreH56 ltac:(lia) PreH17 Hmin q Hq Hne). }
  exact (meow_package_new_spare__exceptional_transitions
    n k tb sz lc sp color nc sz1 tb1 lc1
    ltac:(lia) PreH1 PreH6 PreH50 ltac:(lia) ltac:(lia) PreH62 PreH64
    Hfull Hstrict PreH15).
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_4_split_goal_5 : eliminate_cards_entail_wit_16_4_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Ht : 1 <= sp <= n) by lia.
  assert (Hcap : Znth sp sz 0 < 3).
  { lia. }
  assert (Hnewloc : MeowLocations n k tb1 sz1 lc1).
  { exact (meow_exceptional_locations_flags__exceptional_transitions
      n k tb sz lc sp color sz1 tb1 lc1
      ltac:(lia) ltac:(lia) PreH1 PreH2 PreH6 PreH50
      Ht ltac:(lia) PreH62 Hcap PreH15). }
  exact Hnewloc.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_4_split_goal_6 : eliminate_cards_entail_wit_16_4_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (meow_fresh_update__exceptional_transitions n k tb sz lc
    sp color sz1 tb1 lc1 PreH50 ltac:(lia) ltac:(lia)
    PreH62 PreH15) as [Hsz _]. rewrite Hsz.
  rewrite meow_exceptional_active_sum__exceptional_transitions by lia. lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_4_split_goal_7 : eliminate_cards_entail_wit_16_4_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hsum : 0 <= ListLib.sum (sublist 1 (n+1) sz)).
  { apply meow_active_nonnegative__exceptional_transitions; [lia|].
    intros q Hq. pose proof (proj1 (proj2 PreH50) q Hq). lia. }
  rewrite Zlength_replace_Znth. destruct PreH7 as [Llog _]. lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_4_split_goal_8 : eliminate_cards_entail_wit_16_4_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hsum : 0 <= ListLib.sum (sublist 1 (n+1) sz)).
  { apply meow_active_nonnegative__exceptional_transitions; [lia|].
    intros q Hq. pose proof (proj1 (proj2 PreH50) q Hq). lia. }
  lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_4_split_goal_9 : eliminate_cards_entail_wit_16_4_split_goal_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Ht : 1 <= sp <= n) by lia.
  assert (Hcap : Znth sp sz 0 < 3).
  { lia. }
  assert (Hnewloc : MeowLocations n k tb1 sz1 lc1).
  { exact (meow_exceptional_locations_flags__exceptional_transitions
      n k tb sz lc sp color sz1 tb1 lc1
      ltac:(lia) ltac:(lia) PreH1 PreH2 PreH6 PreH50
      Ht ltac:(lia) PreH62 Hcap PreH15). }
  rename H into Hi. pose proof (PreH35 (i+1) ltac:(lia)) as Hcol.
  pose proof (meow_location_bounds__exceptional_transitions n k tb1 sz1 lc1
    (Znth (i+1) deck 0) ltac:(lia) Hnewloc Hcol) as [Hb Hsz].
  repeat split; try lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_4_split_goal_10 : eliminate_cards_entail_wit_16_4_split_goal_10.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hout : forall q, n < q <= 300 -> Znth q (replace_Znth sp (MeowWanted sp sp sz1) av) 0 = 0).
  { intros q Hq. repeat rewrite Znth_replace_Znth_Diff by
      (repeat rewrite Zlength_replace_Znth; lia).
    apply PreH53. exact Hq. }
  pose proof (meow_available_head__exceptional_transitions n pv1 nx1
    (replace_Znth sp (MeowWanted sp sp sz1) av) h1 ltac:(lia) PreH16 Hout). lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_4_split_goal_11 : eliminate_cards_entail_wit_16_4_split_goal_11.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hout : forall q, n < q <= 300 -> Znth q (replace_Znth sp (MeowWanted sp sp sz1) av) 0 = 0).
  { intros q Hq. repeat rewrite Znth_replace_Znth_Diff by
      (repeat rewrite Zlength_replace_Znth; lia).
    apply PreH53. exact Hq. }
  pose proof (meow_available_head__exceptional_transitions n pv1 nx1
    (replace_Znth sp (MeowWanted sp sp sz1) av) h1 ltac:(lia) PreH16 Hout). lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_4 : eliminate_cards_entail_wit_16_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_4_split_goal_1.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_4_split_goal_2.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_4_split_goal_3.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_4_split_goal_4.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_4_split_goal_5.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_4_split_goal_6.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_4_split_goal_7.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_4_split_goal_8.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_4_split_goal_9.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_4_split_goal_10.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_4_split_goal_11.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_5_split_goal_1 : eliminate_cards_entail_wit_16_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Ht : 1 <= (Znth (Znth event deck 0) lc 0) <= n) by lia.
  assert (Hcap : Znth (Znth (Znth event deck 0) lc 0) sz 0 < 3).
  { pose proof (meow_location_bounds__exceptional_transitions n k tb sz lc
      (Znth event deck 0) ltac:(lia) PreH53 ltac:(lia)) as [_ Hb].
    specialize (Hb PreH20).
    assert (Hne : Znth (Znth event deck 0) lc 0 <> sp).
    { intro E. rewrite E, PreH67 in Hb. lia. }
    pose proof (PreH68 (Znth (Znth event deck 0) lc 0) ltac:(lia)). lia. }
  assert (Hsum : 0 <= ListLib.sum (sublist 1 (n+1) sz)).
  { apply meow_active_nonnegative__exceptional_transitions; [lia|].
    intros q Hq. pose proof (proj1 (proj2 PreH53) q Hq). lia. }
  pose proof (proj1 PreH7) as Llog.
  exact (meow_exceptional_push_trace__exceptional_transitions
    deck n k tb sz lc (Znth (Znth event deck 0) lc 0) color sz1 tb1 lc1 log cnt i
    ltac:(lia) PreH1 PreH6 PreH53 Ht ltac:(lia) PreH65 Hcap
    PreH15 ltac:(lia) ltac:(lia) PreH61 PreH58).
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_5_split_goal_2 : eliminate_cards_entail_wit_16_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (meow_fresh_update__exceptional_transitions n k tb sz lc
    (Znth (Znth event deck 0) lc 0) color sz1 tb1 lc1 PreH53 ltac:(lia) ltac:(lia)
    PreH65 PreH15) as [Hsz _]. subst sz1.
  rename q into q. rename H into Hq.
  repeat rewrite meow_read_replace__exceptional_transitions by
    (repeat rewrite Zlength_replace_Znth; lia).
  destruct (Z.eq_dec q (Znth (Znth event deck 0) lc 0)) as [->|Hne]; [reflexivity|].
  rewrite PreH57 by assumption.
  unfold MeowWanted. rewrite Znth_replace_Znth_Diff by lia. reflexivity.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_5_split_goal_3 : eliminate_cards_entail_wit_16_5_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rename q into q. rename H into Hq.
  repeat rewrite Znth_replace_Znth_Diff by (repeat rewrite Zlength_replace_Znth; lia).
  apply PreH56. exact Hq.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_5_split_goal_4 : eliminate_cards_entail_wit_16_5_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hfull : forall q, 1 <= q <= n -> q<>sp -> Znth q sz 0=2).
  { intros q Hq Hne. apply PreH68. tauto. }
  assert (Hmin : forall q, 1 <= q <= n -> q<>sp ->
    event <= Znth (Znth 0 (Znth q tb (@nil Z)) 0) nc 0).
  { exact (meow_event_first_deadlines__exceptional_transitions
      n k tb sz lc sp deck (i+1) event color nc
      PreH53 ltac:(lia) PreH67 Hfull PreH59 ltac:(lia) PreH77). }
  set (r := Znth (Znth event deck 0) lc 0) in *.
  assert (Hr : 1<=r<=n) by (unfold r;lia).
  pose proof (meow_location_bounds__exceptional_transitions n k tb sz lc
    (Znth event deck 0) ltac:(lia) PreH53 ltac:(lia)) as [_ Hb].
  fold r in Hb. specialize (Hb PreH20).
  assert (Hrs : r<>sp).
  { intro E. rewrite E, PreH67 in Hb. lia. }
  pose proof (Hfull r Hr Hrs) as Htwo.
  assert (Erow : Znth r tb inhabitant = Znth r tb (@nil Z)).
  { apply Znth_indep. destruct PreH6 as [Lt _]. lia. }
  rewrite Erow in PreH19, PreH17.
  assert (Her : Znth (Znth 0 (Znth r tb (@nil Z)) 0) nc 0 = event).
  { destruct (proj1 (proj2 (proj2 PreH53)) r 0 Hr ltac:(lia)) as [Hbc _].
    apply (meow_next_identify__exceptional_transitions deck (i+1)
      (Znth 0 (Znth r tb (@nil Z)) 0) _ event
      (PreH59 _ Hbc) ltac:(lia)); [symmetry;exact PreH19|apply Hmin;assumption]. }
  assert (Hce : event < Znth color nc 0).
  { pose proof (meow_next_distinct_event__exceptional_transitions deck (i+1) color
      (Znth color nc 0) event (PreH59 color ltac:(lia)) ltac:(lia) PreH18). lia. }
  assert (Hother : forall q, 1<=q<=n -> q<>sp -> q<>r ->
    Znth (Znth 0 (Znth r tb (@nil Z)) 0) nc 0 <
      Znth (Znth 0 (Znth q tb (@nil Z)) 0) nc 0).
  { intros q Hq Hqs Hqr. rewrite Her.
    exact (meow_event_strict_deadlines__exceptional_transitions
      n k tb sz lc sp deck (i+1) event nc r
      PreH53 ltac:(lia) PreH67 Hfull PreH59 ltac:(lia) Hmin Hr Hrs Her
      q Hq Hqs Hqr). }
  apply (meow_package_new_triple__exceptional_transitions
    n k tb sz lc sp r color nc sz1 tb1 lc1
    ltac:(lia) PreH1 PreH6 PreH53 ltac:(lia) Hr Hrs ltac:(lia)
    PreH65 PreH67 Hfull); try assumption; rewrite Her;lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_5_split_goal_5 : eliminate_cards_entail_wit_16_5_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Ht : 1 <= (Znth (Znth event deck 0) lc 0) <= n) by lia.
  assert (Hcap : Znth (Znth (Znth event deck 0) lc 0) sz 0 < 3).
  { pose proof (meow_location_bounds__exceptional_transitions n k tb sz lc
      (Znth event deck 0) ltac:(lia) PreH53 ltac:(lia)) as [_ Hb].
    specialize (Hb PreH20).
    assert (Hne : Znth (Znth event deck 0) lc 0 <> sp).
    { intro E. rewrite E, PreH67 in Hb. lia. }
    pose proof (PreH68 (Znth (Znth event deck 0) lc 0) ltac:(lia)). lia. }
  assert (Hnewloc : MeowLocations n k tb1 sz1 lc1).
  { exact (meow_exceptional_locations_flags__exceptional_transitions
      n k tb sz lc (Znth (Znth event deck 0) lc 0) color sz1 tb1 lc1
      ltac:(lia) ltac:(lia) PreH1 PreH2 PreH6 PreH53
      Ht ltac:(lia) PreH65 Hcap PreH15). }
  exact Hnewloc.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_5_split_goal_6 : eliminate_cards_entail_wit_16_5_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (meow_fresh_update__exceptional_transitions n k tb sz lc
    (Znth (Znth event deck 0) lc 0) color sz1 tb1 lc1 PreH53 ltac:(lia) ltac:(lia)
    PreH65 PreH15) as [Hsz _]. rewrite Hsz.
  rewrite meow_exceptional_active_sum__exceptional_transitions by lia. lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_5_split_goal_7 : eliminate_cards_entail_wit_16_5_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hsum : 0 <= ListLib.sum (sublist 1 (n+1) sz)).
  { apply meow_active_nonnegative__exceptional_transitions; [lia|].
    intros q Hq. pose proof (proj1 (proj2 PreH53) q Hq). lia. }
  rewrite Zlength_replace_Znth. destruct PreH7 as [Llog _]. lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_5_split_goal_8 : eliminate_cards_entail_wit_16_5_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hsum : 0 <= ListLib.sum (sublist 1 (n+1) sz)).
  { apply meow_active_nonnegative__exceptional_transitions; [lia|].
    intros q Hq. pose proof (proj1 (proj2 PreH53) q Hq). lia. }
  lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_5_split_goal_9 : eliminate_cards_entail_wit_16_5_split_goal_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Ht : 1 <= (Znth (Znth event deck 0) lc 0) <= n) by lia.
  assert (Hcap : Znth (Znth (Znth event deck 0) lc 0) sz 0 < 3).
  { pose proof (meow_location_bounds__exceptional_transitions n k tb sz lc
      (Znth event deck 0) ltac:(lia) PreH53 ltac:(lia)) as [_ Hb].
    specialize (Hb PreH20).
    assert (Hne : Znth (Znth event deck 0) lc 0 <> sp).
    { intro E. rewrite E, PreH67 in Hb. lia. }
    pose proof (PreH68 (Znth (Znth event deck 0) lc 0) ltac:(lia)). lia. }
  assert (Hnewloc : MeowLocations n k tb1 sz1 lc1).
  { exact (meow_exceptional_locations_flags__exceptional_transitions
      n k tb sz lc (Znth (Znth event deck 0) lc 0) color sz1 tb1 lc1
      ltac:(lia) ltac:(lia) PreH1 PreH2 PreH6 PreH53
      Ht ltac:(lia) PreH65 Hcap PreH15). }
  rename H into Hi. pose proof (PreH38 (i+1) ltac:(lia)) as Hcol.
  pose proof (meow_location_bounds__exceptional_transitions n k tb1 sz1 lc1
    (Znth (i+1) deck 0) ltac:(lia) Hnewloc Hcol) as [Hb Hsz].
  repeat split; try lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_5_split_goal_10 : eliminate_cards_entail_wit_16_5_split_goal_10.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hout : forall q, n < q <= 300 -> Znth q (replace_Znth (Znth (Znth event deck 0) lc 0) (MeowWanted (Znth (Znth event deck 0) lc 0) sp sz1) av) 0 = 0).
  { intros q Hq. repeat rewrite Znth_replace_Znth_Diff by
      (repeat rewrite Zlength_replace_Znth; lia).
    apply PreH56. exact Hq. }
  pose proof (meow_available_head__exceptional_transitions n pv1 nx1
    (replace_Znth (Znth (Znth event deck 0) lc 0) (MeowWanted (Znth (Znth event deck 0) lc 0) sp sz1) av) h1 ltac:(lia) PreH16 Hout). lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_5_split_goal_11 : eliminate_cards_entail_wit_16_5_split_goal_11.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hout : forall q, n < q <= 300 -> Znth q (replace_Znth (Znth (Znth event deck 0) lc 0) (MeowWanted (Znth (Znth event deck 0) lc 0) sp sz1) av) 0 = 0).
  { intros q Hq. repeat rewrite Znth_replace_Znth_Diff by
      (repeat rewrite Zlength_replace_Znth; lia).
    apply PreH56. exact Hq. }
  pose proof (meow_available_head__exceptional_transitions n pv1 nx1
    (replace_Znth (Znth (Znth event deck 0) lc 0) (MeowWanted (Znth (Znth event deck 0) lc 0) sp sz1) av) h1 ltac:(lia) PreH16 Hout). lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_5 : eliminate_cards_entail_wit_16_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_5_split_goal_1.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_5_split_goal_2.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_5_split_goal_3.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_5_split_goal_4.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_5_split_goal_5.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_5_split_goal_6.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_5_split_goal_7.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_5_split_goal_8.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_5_split_goal_9.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_5_split_goal_10.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_5_split_goal_11.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_6_split_goal_1 : eliminate_cards_entail_wit_16_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Ht : 1 <= sp <= n) by lia.
  assert (Hcap : Znth sp sz 0 < 3).
  { lia. }
  assert (Hsum : 0 <= ListLib.sum (sublist 1 (n+1) sz)).
  { apply meow_active_nonnegative__exceptional_transitions; [lia|].
    intros q Hq. pose proof (proj1 (proj2 PreH69) q Hq). lia. }
  pose proof (proj1 PreH23) as Llog.
  exact (meow_exceptional_push_trace__exceptional_transitions
    deck n k tb sz lc sp color sz1 tb1 lc1 log cnt i
    ltac:(lia) PreH17 PreH22 PreH69 Ht ltac:(lia) PreH81 Hcap
    PreH31 ltac:(lia) ltac:(lia) PreH77 PreH74).
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_6_split_goal_2 : eliminate_cards_entail_wit_16_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (meow_fresh_update__exceptional_transitions n k tb sz lc
    sp color sz1 tb1 lc1 PreH69 ltac:(lia) ltac:(lia)
    PreH81 PreH31) as [Hsz _]. subst sz1.
  rename q into q. rename H into Hq.
  repeat rewrite meow_read_replace__exceptional_transitions by
    (repeat rewrite Zlength_replace_Znth; lia).
  destruct (Z.eq_dec q (Znth (Znth event deck 0) lc 0)) as [->|Hnew]; [reflexivity|].
  destruct (Z.eq_dec q sp) as [->|Hold]; [reflexivity|].
  rewrite PreH73 by assumption. unfold MeowWanted.
  rewrite Znth_replace_Znth_Diff by lia.
  rewrite PreH84 by lia. rewrite !Z.ltb_irrefl, !andb_false_r. reflexivity.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_6_split_goal_3 : eliminate_cards_entail_wit_16_6_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rename q into q. rename H into Hq.
  repeat rewrite Znth_replace_Znth_Diff by (repeat rewrite Zlength_replace_Znth; lia).
  apply PreH72. exact Hq.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_6_split_goal_4 : eliminate_cards_entail_wit_16_6_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hfull : forall q, 1 <= q <= n -> q<>sp -> Znth q sz 0=2).
  { intros q Hq Hne. apply PreH84. tauto. }
  assert (Hmin : forall q, 1 <= q <= n -> q<>sp ->
    event <= Znth (Znth 0 (Znth q tb (@nil Z)) 0) nc 0).
  { exact (meow_event_first_deadlines__exceptional_transitions
      n k tb sz lc sp deck (i+1) event color nc
      PreH69 ltac:(lia) PreH83 Hfull PreH75 ltac:(lia) PreH93). }
  set (r := Znth (Znth event deck 0) lc 0) in *.
  assert (Hr : 1<=r<=n) by (unfold r;lia).
  pose proof (meow_location_bounds__exceptional_transitions n k tb sz lc
    (Znth event deck 0) ltac:(lia) PreH69 ltac:(lia)) as [_ Hb].
  fold r in Hb. specialize (Hb PreH36).
  assert (Hrs : r<>sp).
  { intro E. rewrite E, PreH83 in Hb. lia. }
  pose proof (Hfull r Hr Hrs) as Htwo.
  assert (Erow : Znth r tb inhabitant = Znth r tb (@nil Z)).
  { apply Znth_indep. destruct PreH22 as [Lt _]. lia. }
  rewrite Erow in PreH35, PreH33.
  assert (Her : Znth (Znth 0 (Znth r tb (@nil Z)) 0) nc 0 = event).
  { destruct (proj1 (proj2 (proj2 PreH69)) r 0 Hr ltac:(lia)) as [Hbc _].
    apply (meow_next_identify__exceptional_transitions deck (i+1)
      (Znth 0 (Znth r tb (@nil Z)) 0) _ event
      (PreH75 _ Hbc) ltac:(lia)); [symmetry;exact PreH35|apply Hmin;assumption]. }
  assert (Hce : event < Znth color nc 0).
  { pose proof (meow_next_distinct_event__exceptional_transitions deck (i+1) color
      (Znth color nc 0) event (PreH75 color ltac:(lia)) ltac:(lia) PreH34). lia. }
  assert (Hother : forall q, 1<=q<=n -> q<>sp -> q<>r ->
    Znth (Znth 0 (Znth r tb (@nil Z)) 0) nc 0 <
      Znth (Znth 0 (Znth q tb (@nil Z)) 0) nc 0).
  { intros q Hq Hqs Hqr. rewrite Her.
    exact (meow_event_strict_deadlines__exceptional_transitions
      n k tb sz lc sp deck (i+1) event nc r
      PreH69 ltac:(lia) PreH83 Hfull PreH75 ltac:(lia) Hmin Hr Hrs Her
      q Hq Hqs Hqr). }
  assert (Htopne : Znth event deck 0 <> Znth 1 (Znth r tb (@nil Z)) 0).
  { intro E.
    assert (Eqc : Znth 0 (Znth r tb (@nil Z)) 0 = Znth 1 (Znth r tb (@nil Z)) 0)
      by congruence.
    pose proof (meow_live_unique__exceptional_transitions n k tb sz lc
      r 0 r 1 PreH69 Hr ltac:(lia) Hr ltac:(lia) Eqc) as [_ Ebad]. lia. }
  destruct (proj1 (proj2 (proj2 PreH69)) r 1 Hr ltac:(lia)) as [Htc _].
  pose proof (meow_next_distinct_event__exceptional_transitions deck (i+1)
    (Znth 1 (Znth r tb (@nil Z)) 0)
    (Znth (Znth 1 (Znth r tb (@nil Z)) 0) nc 0) event
    (PreH75 _ Htc) ltac:(lia) Htopne) as Hnotat.
  apply (meow_exceptional_package_transition__exceptional_transitions
    n k tb sz lc sp r color nc sz1 tb1 lc1
    ltac:(lia) PreH17 PreH22 PreH69 ltac:(lia) Hr Hrs ltac:(lia)
    PreH81 PreH83 Hfull); try assumption; rewrite Her;lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_6_split_goal_5 : eliminate_cards_entail_wit_16_6_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Ht : 1 <= sp <= n) by lia.
  assert (Hcap : Znth sp sz 0 < 3).
  { lia. }
  assert (Hnewloc : MeowLocations n k tb1 sz1 lc1).
  { exact (meow_exceptional_locations_flags__exceptional_transitions
      n k tb sz lc sp color sz1 tb1 lc1
      ltac:(lia) ltac:(lia) PreH17 PreH18 PreH22 PreH69
      Ht ltac:(lia) PreH81 Hcap PreH31). }
  exact Hnewloc.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_6_split_goal_6 : eliminate_cards_entail_wit_16_6_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (meow_fresh_update__exceptional_transitions n k tb sz lc
    sp color sz1 tb1 lc1 PreH69 ltac:(lia) ltac:(lia)
    PreH81 PreH31) as [Hsz _]. rewrite Hsz.
  rewrite meow_exceptional_active_sum__exceptional_transitions by lia. lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_6_split_goal_7 : eliminate_cards_entail_wit_16_6_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hsum : 0 <= ListLib.sum (sublist 1 (n+1) sz)).
  { apply meow_active_nonnegative__exceptional_transitions; [lia|].
    intros q Hq. pose proof (proj1 (proj2 PreH69) q Hq). lia. }
  rewrite Zlength_replace_Znth. destruct PreH23 as [Llog _]. lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_6_split_goal_8 : eliminate_cards_entail_wit_16_6_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hsum : 0 <= ListLib.sum (sublist 1 (n+1) sz)).
  { apply meow_active_nonnegative__exceptional_transitions; [lia|].
    intros q Hq. pose proof (proj1 (proj2 PreH69) q Hq). lia. }
  lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_6_split_goal_9 : eliminate_cards_entail_wit_16_6_split_goal_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Ht : 1 <= sp <= n) by lia.
  assert (Hcap : Znth sp sz 0 < 3).
  { lia. }
  assert (Hnewloc : MeowLocations n k tb1 sz1 lc1).
  { exact (meow_exceptional_locations_flags__exceptional_transitions
      n k tb sz lc sp color sz1 tb1 lc1
      ltac:(lia) ltac:(lia) PreH17 PreH18 PreH22 PreH69
      Ht ltac:(lia) PreH81 Hcap PreH31). }
  rename H into Hi. pose proof (PreH54 (i+1) ltac:(lia)) as Hcol.
  pose proof (meow_location_bounds__exceptional_transitions n k tb1 sz1 lc1
    (Znth (i+1) deck 0) ltac:(lia) Hnewloc Hcol) as [Hb Hsz].
  repeat split; try lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_6_split_goal_10 : eliminate_cards_entail_wit_16_6_split_goal_10.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hout : forall q, n < q <= 300 -> Znth q (replace_Znth (Znth (Znth event deck 0) lc 0) (MeowWanted (Znth (Znth event deck 0) lc 0) (Znth (Znth event deck 0) lc 0) sz1) (replace_Znth sp (MeowWanted sp (Znth (Znth event deck 0) lc 0) sz1) (replace_Znth sp (MeowWanted sp sp sz1) av))) 0 = 0).
  { intros q Hq. repeat rewrite Znth_replace_Znth_Diff by
      (repeat rewrite Zlength_replace_Znth; lia).
    apply PreH72. exact Hq. }
  pose proof (meow_available_head__exceptional_transitions n pv1_3 nx1_3
    (replace_Znth (Znth (Znth event deck 0) lc 0) (MeowWanted (Znth (Znth event deck 0) lc 0) (Znth (Znth event deck 0) lc 0) sz1) (replace_Znth sp (MeowWanted sp (Znth (Znth event deck 0) lc 0) sz1) (replace_Znth sp (MeowWanted sp sp sz1) av))) h1_3 ltac:(lia) PreH8 Hout). lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_6_split_goal_11 : eliminate_cards_entail_wit_16_6_split_goal_11.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hout : forall q, n < q <= 300 -> Znth q (replace_Znth (Znth (Znth event deck 0) lc 0) (MeowWanted (Znth (Znth event deck 0) lc 0) (Znth (Znth event deck 0) lc 0) sz1) (replace_Znth sp (MeowWanted sp (Znth (Znth event deck 0) lc 0) sz1) (replace_Znth sp (MeowWanted sp sp sz1) av))) 0 = 0).
  { intros q Hq. repeat rewrite Znth_replace_Znth_Diff by
      (repeat rewrite Zlength_replace_Znth; lia).
    apply PreH72. exact Hq. }
  pose proof (meow_available_head__exceptional_transitions n pv1_3 nx1_3
    (replace_Znth (Znth (Znth event deck 0) lc 0) (MeowWanted (Znth (Znth event deck 0) lc 0) (Znth (Znth event deck 0) lc 0) sz1) (replace_Znth sp (MeowWanted sp (Znth (Znth event deck 0) lc 0) sz1) (replace_Znth sp (MeowWanted sp sp sz1) av))) h1_3 ltac:(lia) PreH8 Hout). lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_6_split_goal_12 : eliminate_cards_entail_wit_16_6_split_goal_12.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_eliminate_cards_entail_wit_16_6 : eliminate_cards_entail_wit_16_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_6_split_goal_1.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_6_split_goal_2.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_6_split_goal_3.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_6_split_goal_4.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_6_split_goal_5.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_6_split_goal_6.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_6_split_goal_7.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_6_split_goal_8.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_6_split_goal_9.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_6_split_goal_10.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_6_split_goal_11.
  - Goal_apply proof_of_eliminate_cards_entail_wit_16_6_split_goal_12.
Qed.

Lemma proof_of_eliminate_cards_return_wit_1_split_goal_1 : eliminate_cards_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply (meow_final_spec__final_result deck n k tb sz lc cnt log).
  - lia.
  - exact PreH10.
  - exact PreH5.
  - exact PreH32.
  - exact PreH19.
  - lia.
  - exact PreH30.
  - replace (Zlength deck) with i by lia. exact PreH37.
Qed.

Lemma proof_of_eliminate_cards_return_wit_1 : eliminate_cards_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_eliminate_cards_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_eliminate_cards_partial_solve_wit_10_pure_split_goal_1 : eliminate_cards_partial_solve_wit_10_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: dump_pre_spatial.
  all: rewrite PreH34 by lia.
  all: lia.
Qed.

Lemma proof_of_eliminate_cards_partial_solve_wit_10_pure_split_goal_2 : eliminate_cards_partial_solve_wit_10_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: dump_pre_spatial.
  all: rewrite PreH34 by lia.
  all: lia.
Qed.

Lemma proof_of_eliminate_cards_partial_solve_wit_10_pure : eliminate_cards_partial_solve_wit_10_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_eliminate_cards_partial_solve_wit_10_pure_split_goal_1.
  - Goal_apply proof_of_eliminate_cards_partial_solve_wit_10_pure_split_goal_2.
Qed.

Lemma proof_of_eliminate_cards_partial_solve_wit_17_pure_split_goal_1 : eliminate_cards_partial_solve_wit_17_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: pose proof (PreH45 PreH20) as Hb; intuition lia.
Qed.

Lemma proof_of_eliminate_cards_partial_solve_wit_17_pure_split_goal_2 : eliminate_cards_partial_solve_wit_17_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: pose proof (meow_potential_call_capacity__ordinary_call_safety
    n k tb sz lc cnt i m ltac:(lia) PreH24 PreH51
    PreH20 PreH34 PreH50) as [Hcap _]; exact Hcap.
Qed.

Lemma proof_of_eliminate_cards_partial_solve_wit_17_pure_split_goal_3 : eliminate_cards_partial_solve_wit_17_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: intros.
  all: replace (Znth (Znth (Znth i deck 0) lc 0) sz 0 - 1) with 2 in PreH19 by lia.
  all: exact PreH19.
Qed.

Lemma proof_of_eliminate_cards_partial_solve_wit_17_pure : eliminate_cards_partial_solve_wit_17_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_eliminate_cards_partial_solve_wit_17_pure_split_goal_1.
  - Goal_apply proof_of_eliminate_cards_partial_solve_wit_17_pure_split_goal_2.
  - Goal_apply proof_of_eliminate_cards_partial_solve_wit_17_pure_split_goal_3.
Qed.

Lemma proof_of_eliminate_cards_partial_solve_wit_18_pure_split_goal_1 : eliminate_cards_partial_solve_wit_18_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: pose proof (PreH45 PreH20) as Hb; intuition lia.
Qed.

Lemma proof_of_eliminate_cards_partial_solve_wit_18_pure_split_goal_2 : eliminate_cards_partial_solve_wit_18_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: pose proof (meow_located_not_top_is_bottom__ordinary_call_safety
    deck n k tb sz lc sp nc i (Znth i deck 0)
    (Znth (Znth i deck 0) lc 0) inhabitant
    ltac:(lia) PreH29 PreH51 PreH52 PreH57 ltac:(lia) ltac:(lia)
    ltac:(apply PreH37; lia) eq_refl eq_refl PreH59 PreH19)
    as [Hnotsp [Hsize [Hempty Hbottom]]].
  all: exact Hnotsp.
Qed.

Lemma proof_of_eliminate_cards_partial_solve_wit_18_pure_split_goal_3 : eliminate_cards_partial_solve_wit_18_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: pose proof (meow_located_not_top_is_bottom__ordinary_call_safety
    deck n k tb sz lc sp nc i (Znth i deck 0)
    (Znth (Znth i deck 0) lc 0) inhabitant
    ltac:(lia) PreH29 PreH51 PreH52 PreH57 ltac:(lia) ltac:(lia)
    ltac:(apply PreH37; lia) eq_refl eq_refl PreH59 PreH19)
    as [Hnotsp [Hsize [Hempty Hbottom]]].
  all: pose proof (PreH45 PreH20) as Hb.
  all: pose proof (meow_potential_call_capacity__ordinary_call_safety
    n k tb sz lc cnt i m ltac:(lia) PreH24 PreH51
    PreH20 PreH34 PreH50) as [_ Hcap].
  all: apply (Hcap (Znth (Znth i deck 0) lc 0)); [intuition lia|exact Hsize].
Qed.

Lemma proof_of_eliminate_cards_partial_solve_wit_18_pure_split_goal_4 : eliminate_cards_partial_solve_wit_18_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: pose proof (meow_located_not_top_is_bottom__ordinary_call_safety
    deck n k tb sz lc sp nc i (Znth i deck 0)
    (Znth (Znth i deck 0) lc 0) inhabitant
    ltac:(lia) PreH29 PreH51 PreH52 PreH57 ltac:(lia) ltac:(lia)
    ltac:(apply PreH37; lia) eq_refl eq_refl PreH59 PreH19)
    as [Hnotsp [Hsize [Hempty Hbottom]]].
  all: exact Hsize.
Qed.

Lemma proof_of_eliminate_cards_partial_solve_wit_18_pure_split_goal_5 : eliminate_cards_partial_solve_wit_18_pure_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: pose proof (meow_located_not_top_is_bottom__ordinary_call_safety
    deck n k tb sz lc sp nc i (Znth i deck 0)
    (Znth (Znth i deck 0) lc 0) inhabitant
    ltac:(lia) PreH29 PreH51 PreH52 PreH57 ltac:(lia) ltac:(lia)
    ltac:(apply PreH37; lia) eq_refl eq_refl PreH59 PreH19)
    as [Hnotsp [Hsize [Hempty Hbottom]]].
  all: exact Hempty.
Qed.

Lemma proof_of_eliminate_cards_partial_solve_wit_18_pure_split_goal_6 : eliminate_cards_partial_solve_wit_18_pure_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: pose proof (meow_located_not_top_is_bottom__ordinary_call_safety
    deck n k tb sz lc sp nc i (Znth i deck 0)
    (Znth (Znth i deck 0) lc 0) inhabitant
    ltac:(lia) PreH29 PreH51 PreH52 PreH57 ltac:(lia) ltac:(lia)
    ltac:(apply PreH37; lia) eq_refl eq_refl PreH59 PreH19)
    as [Hnotsp [Hsize [Hempty Hbottom]]].
  all: exact Hbottom.
Qed.

Lemma proof_of_eliminate_cards_partial_solve_wit_18_pure : eliminate_cards_partial_solve_wit_18_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_eliminate_cards_partial_solve_wit_18_pure_split_goal_1.
  - Goal_apply proof_of_eliminate_cards_partial_solve_wit_18_pure_split_goal_2.
  - Goal_apply proof_of_eliminate_cards_partial_solve_wit_18_pure_split_goal_3.
  - Goal_apply proof_of_eliminate_cards_partial_solve_wit_18_pure_split_goal_4.
  - Goal_apply proof_of_eliminate_cards_partial_solve_wit_18_pure_split_goal_5.
  - Goal_apply proof_of_eliminate_cards_partial_solve_wit_18_pure_split_goal_6.
Qed.

Lemma proof_of_eliminate_cards_partial_solve_wit_19_pure_split_goal_1 : eliminate_cards_partial_solve_wit_19_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: pose proof (meow_potential_call_capacity__ordinary_call_safety
    n k tb sz lc cnt i m ltac:(lia) PreH23 PreH50
    PreH19 PreH33 PreH49) as [Hcap _]; exact Hcap.
Qed.

Lemma proof_of_eliminate_cards_partial_solve_wit_19_pure_split_goal_2 : eliminate_cards_partial_solve_wit_19_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: destruct PreH50 as [_ [Hsize _]].
  all: pose proof (Hsize h ltac:(lia)); lia.
Qed.

Lemma proof_of_eliminate_cards_partial_solve_wit_19_pure_split_goal_3 : eliminate_cards_partial_solve_wit_19_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: destruct PreH50 as [_ [Hsize _]].
  all: pose proof (Hsize h ltac:(lia)); lia.
Qed.

Lemma proof_of_eliminate_cards_partial_solve_wit_19_pure_split_goal_4 : eliminate_cards_partial_solve_wit_19_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: intros.
  all: pose proof (meow_wanted_head_small__ordinary_call_safety
    n sp sz pv nx av h ltac:(lia) PreH52 PreH59 PreH54) as Hsmall; lia.
Qed.

Lemma proof_of_eliminate_cards_partial_solve_wit_19_pure : eliminate_cards_partial_solve_wit_19_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_eliminate_cards_partial_solve_wit_19_pure_split_goal_1.
  - Goal_apply proof_of_eliminate_cards_partial_solve_wit_19_pure_split_goal_2.
  - Goal_apply proof_of_eliminate_cards_partial_solve_wit_19_pure_split_goal_3.
  - Goal_apply proof_of_eliminate_cards_partial_solve_wit_19_pure_split_goal_4.
Qed.

Lemma proof_of_eliminate_cards_partial_solve_wit_27_pure_split_goal_1 : eliminate_cards_partial_solve_wit_27_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: (dump_pre_spatial; match goal with Hloc : MeowLocations ?n ?k ?tb ?sz ?lc |- _ => pose proof (meow_active_nonnegative__exceptional_call_safety n k tb sz lc ltac:(lia) ltac:(lia) Hloc) as Hsum end; lia).
Qed.

Lemma proof_of_eliminate_cards_partial_solve_wit_27_pure : eliminate_cards_partial_solve_wit_27_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_eliminate_cards_partial_solve_wit_27_pure_split_goal_1.
Qed.

Lemma proof_of_eliminate_cards_partial_solve_wit_32_pure_split_goal_1 : eliminate_cards_partial_solve_wit_32_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: (dump_pre_spatial; lia).
Qed.

Lemma proof_of_eliminate_cards_partial_solve_wit_32_pure_split_goal_2 : eliminate_cards_partial_solve_wit_32_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: (dump_pre_spatial; match goal with Hloc : MeowLocations ?n ?k ?tb ?sz ?lc |- _ => pose proof (meow_active_nonnegative__exceptional_call_safety n k tb sz lc ltac:(lia) ltac:(lia) Hloc) as Hsum end; lia).
Qed.

Lemma proof_of_eliminate_cards_partial_solve_wit_32_pure_split_goal_3 : eliminate_cards_partial_solve_wit_32_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: (dump_pre_spatial; pose proof (meow_event_call_bounds__exceptional_call_safety n k tb sz lc sp (Znth event deck 0) PreH59 ltac:(lia) PreH26 PreH73 ltac:(intros q Hq Hne; apply PreH74; tauto)) as [Hb [Hne Hsize]]; lia).
Qed.

Lemma proof_of_eliminate_cards_partial_solve_wit_32_pure_split_goal_4 : eliminate_cards_partial_solve_wit_32_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: (dump_pre_spatial; pose proof (meow_event_call_bounds__exceptional_call_safety n k tb sz lc sp (Znth event deck 0) PreH59 ltac:(lia) PreH26 PreH73 ltac:(intros q Hq Hne; apply PreH74; tauto)) as [Hb [Hne Hsize]]; lia).
Qed.

Lemma proof_of_eliminate_cards_partial_solve_wit_32_pure_split_goal_5 : eliminate_cards_partial_solve_wit_32_pure_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: (dump_pre_spatial; pose proof (meow_event_call_bounds__exceptional_call_safety n k tb sz lc sp (Znth event deck 0) PreH59 ltac:(lia) PreH26 PreH73 ltac:(intros q Hq Hne; apply PreH74; tauto)) as [Hb [Hne Hsize]]; lia).
Qed.

Lemma proof_of_eliminate_cards_partial_solve_wit_32_pure : eliminate_cards_partial_solve_wit_32_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_eliminate_cards_partial_solve_wit_32_pure_split_goal_1.
  - Goal_apply proof_of_eliminate_cards_partial_solve_wit_32_pure_split_goal_2.
  - Goal_apply proof_of_eliminate_cards_partial_solve_wit_32_pure_split_goal_3.
  - Goal_apply proof_of_eliminate_cards_partial_solve_wit_32_pure_split_goal_4.
  - Goal_apply proof_of_eliminate_cards_partial_solve_wit_32_pure_split_goal_5.
Qed.

Lemma proof_of_eliminate_cards_partial_solve_wit_33_pure_split_goal_1 : eliminate_cards_partial_solve_wit_33_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: (dump_pre_spatial; match goal with Hloc : MeowLocations ?n ?k ?tb ?sz ?lc |- _ => pose proof (meow_active_nonnegative__exceptional_call_safety n k tb sz lc ltac:(lia) ltac:(lia) Hloc) as Hsum end; lia).
Qed.

Lemma proof_of_eliminate_cards_partial_solve_wit_33_pure : eliminate_cards_partial_solve_wit_33_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_eliminate_cards_partial_solve_wit_33_pure_split_goal_1.
Qed.

Lemma proof_of_eliminate_cards_partial_solve_wit_34_pure_split_goal_1 : eliminate_cards_partial_solve_wit_34_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: (dump_pre_spatial; lia).
Qed.

Lemma proof_of_eliminate_cards_partial_solve_wit_34_pure_split_goal_2 : eliminate_cards_partial_solve_wit_34_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: (dump_pre_spatial; pose proof (meow_empty_push_size__exceptional_call_safety sp color sz tb lc sz1 tb1 lc1 PreH89 PreH37) as Heq; rewrite Heq; rewrite Znth_replace_Znth_Same by (rewrite PreH23; lia); lia).
Qed.

Lemma proof_of_eliminate_cards_partial_solve_wit_34_pure_split_goal_3 : eliminate_cards_partial_solve_wit_34_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: (dump_pre_spatial; pose proof (meow_empty_push_size__exceptional_call_safety sp color sz tb lc sz1 tb1 lc1 PreH89 PreH37) as Heq; rewrite Heq; rewrite Znth_replace_Znth_Same by (rewrite PreH23; lia); lia).
Qed.

Lemma proof_of_eliminate_cards_partial_solve_wit_34_pure : eliminate_cards_partial_solve_wit_34_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_eliminate_cards_partial_solve_wit_34_pure_split_goal_1.
  - Goal_apply proof_of_eliminate_cards_partial_solve_wit_34_pure_split_goal_2.
  - Goal_apply proof_of_eliminate_cards_partial_solve_wit_34_pure_split_goal_3.
Qed.

Lemma proof_of_eliminate_cards_partial_solve_wit_35_pure_split_goal_1 : eliminate_cards_partial_solve_wit_35_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: (dump_pre_spatial; lia).
Qed.

Lemma proof_of_eliminate_cards_partial_solve_wit_35_pure_split_goal_2 : eliminate_cards_partial_solve_wit_35_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: (dump_pre_spatial; lia).
Qed.

Lemma proof_of_eliminate_cards_partial_solve_wit_35_pure_split_goal_3 : eliminate_cards_partial_solve_wit_35_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: (dump_pre_spatial; pose proof (meow_event_call_bounds__exceptional_call_safety n k tb sz lc sp (Znth event deck 0) PreH83 ltac:(lia) PreH50 PreH97 ltac:(intros q Hq Hne; apply PreH98; tauto)) as [Hb [Hne Hsize]]; pose proof (meow_empty_push_size__exceptional_call_safety sp color sz tb lc sz1 tb1 lc1 PreH97 PreH45) as Heq; rewrite Heq; rewrite Znth_replace_Znth_Diff by (rewrite ?PreH31; lia); lia).
Qed.

Lemma proof_of_eliminate_cards_partial_solve_wit_35_pure_split_goal_4 : eliminate_cards_partial_solve_wit_35_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: (dump_pre_spatial; pose proof (meow_event_call_bounds__exceptional_call_safety n k tb sz lc sp (Znth event deck 0) PreH83 ltac:(lia) PreH50 PreH97 ltac:(intros q Hq Hne; apply PreH98; tauto)) as [Hb [Hne Hsize]]; pose proof (meow_empty_push_size__exceptional_call_safety sp color sz tb lc sz1 tb1 lc1 PreH97 PreH45) as Heq; rewrite Heq; rewrite Znth_replace_Znth_Diff by (rewrite ?PreH31; lia); lia).
Qed.

Lemma proof_of_eliminate_cards_partial_solve_wit_35_pure : eliminate_cards_partial_solve_wit_35_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_eliminate_cards_partial_solve_wit_35_pure_split_goal_1.
  - Goal_apply proof_of_eliminate_cards_partial_solve_wit_35_pure_split_goal_2.
  - Goal_apply proof_of_eliminate_cards_partial_solve_wit_35_pure_split_goal_3.
  - Goal_apply proof_of_eliminate_cards_partial_solve_wit_35_pure_split_goal_4.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_12_split_goal_1 : eliminate_cards_entail_wit_12_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (Z.eq_dec q stack) as [Heq | Hneq].
  - subst q. rewrite Znth_replace_Znth_Same by lia.
    unfold MeowWanted. rewrite PreH30 by lia.
    destruct (Z.eq_dec stack n) as [Heq | Hneq].
    + subst stack. rewrite Z.eqb_refl. cbn. split; intros; lia.
    + apply Z.eqb_neq in Hneq. rewrite Hneq. cbn. split; intros; lia.
  - rewrite Znth_replace_Znth_Diff by lia.
    destruct (PreH36 q ltac:(lia)) as [Hbefore Hafter].
    split; intros; [apply Hbefore | apply Hafter]; lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_12_split_goal_2 : eliminate_cards_entail_wit_12_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite Znth_replace_Znth_Diff by lia. apply PreH35. lia.
Qed.

Lemma proof_of_eliminate_cards_entail_wit_12 : eliminate_cards_entail_wit_12.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_eliminate_cards_entail_wit_12_split_goal_1.
  - Goal_apply proof_of_eliminate_cards_entail_wit_12_split_goal_2.
Qed.
