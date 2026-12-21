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
From SimpleC.EE.LLM_bench.NOIP.y2010.P1190 Require Import water_queue_c_program water_queue_goal.
From SimpleC.EE.LLM_bench.NOIP.y2010.P1190 Require Import water_queue_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2010.P1190.water_queue_lib.
Local Open Scope sac.

Lemma proof_of_water_queue_safety_wit_12_split_goal_1 : water_queue_safety_wit_12_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH13 student ltac:(lia)) as Hwater.
  pose proof (PreH14 best ltac:(lia)) as Hready.
  dump_pre_spatial.
  change (Znth best f 0 + Znth student w 0 <= 2147483647).
  lia.
Qed.

Lemma proof_of_water_queue_safety_wit_12_split_goal_2 : water_queue_safety_wit_12_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH13 student ltac:(lia)) as Hwater.
  pose proof (PreH14 best ltac:(lia)) as Hready.
  dump_pre_spatial.
  change (-2147483648 <= Znth best f 0 + Znth student w 0).
  lia.
Qed.

Lemma proof_of_water_queue_safety_wit_12 : water_queue_safety_wit_12.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_water_queue_safety_wit_12_split_goal_1.
  - Goal_apply proof_of_water_queue_safety_wit_12_split_goal_2.
Qed.

Lemma proof_of_water_queue_entail_wit_1_split_goal_1 : water_queue_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_water_queue_entail_wit_1 : water_queue_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_water_queue_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_water_queue_entail_wit_3 : water_queue_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (tap = m) by lia.
  subst tap.
  rewrite (IntArray.undef_seg_empty finish m).
  sep_apply_l_atomic (IntArray.seg_to_full finish 0 m z).
  rewrite Z.add_0_r, Z.sub_0_r.
  Exists z 0 m.
  split_pure_spatial.
  - cancel (IntArray.full finish m z).
    cancel.
  - split_pures; dump_pre_spatial; try lia.
    + exact PreH9.
    + intros k Hk. rewrite PreH10 by exact Hk. lia.
    + apply water_prefix_zero__initialization. exact PreH10.
Qed.

Lemma proof_of_water_queue_entail_wit_4_split_goal_1 : water_queue_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(assert (k = 0) by lia; subst k; lia).
Qed.

Lemma proof_of_water_queue_entail_wit_4 : water_queue_entail_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_water_queue_entail_wit_4_split_goal_1.
Qed.

Lemma proof_of_water_queue_entail_wit_6_split_goal_1 : water_queue_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth in PreH2.
  apply water_prefix_extend__schedule_append; try lia; auto.
  - specialize (PreH15 student ltac:(lia)). lia.
  - intros tap_index Htap. apply PreH17. lia.
Qed.

Lemma proof_of_water_queue_entail_wit_6_split_goal_2 : water_queue_entail_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth in PreH2.
  destruct (Z.eq_dec k best) as [Heq|Hneq].
  - subst k. rewrite Znth_replace_Znth_Same by lia.
    specialize (PreH15 student ltac:(lia)).
    specialize (PreH16 best ltac:(lia)). lia.
  - rewrite Znth_replace_Znth_Diff by lia.
    specialize (PreH16 k ltac:(lia)). lia.
Qed.

Lemma proof_of_water_queue_entail_wit_6 : water_queue_entail_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_water_queue_entail_wit_6_split_goal_1.
  - Goal_apply proof_of_water_queue_entail_wit_6_split_goal_2.
Qed.

Lemma proof_of_water_queue_entail_wit_7_split_goal_1 : water_queue_entail_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(assert (student = n) by lia; subst student; assumption).
Qed.

Lemma proof_of_water_queue_entail_wit_7_split_goal_2 : water_queue_entail_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_water_queue_entail_wit_7_split_goal_3 : water_queue_entail_wit_7_split_goal_3.
Proof.
  LLM_pre_process ltac:(assert (student = n) by lia; subst student; auto).
  assert (student = n) by lia.
  subst student.
  apply PreH13; assumption.
Qed.

Lemma proof_of_water_queue_entail_wit_7 : water_queue_entail_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_water_queue_entail_wit_7_split_goal_1.
  - Goal_apply proof_of_water_queue_entail_wit_7_split_goal_2.
  - Goal_apply proof_of_water_queue_entail_wit_7_split_goal_3.
Qed.

Lemma proof_of_water_queue_entail_wit_8_1 : water_queue_entail_wit_8_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH14 tap ltac:(lia)) as Hcurrent.
  assert (Hmaximum : forall k, 0 <= k < tap + 1 ->
      Znth k f 0 <= Znth tap f 0).
  { intros tap_index Hk. destruct (Z.eq_dec tap_index tap) as [Heq | Hneq].
    - subst tap_index. lia.
    - pose proof (PreH15 tap_index ltac:(lia)). lia. }
  Left.
  Exists f (tap + 1) student (Znth tap f 0) tap.
  split_pure_spatial.
  - cancel.
    cancel (&("water") # Ptr |-> water).
    cancel (&("n") # Int |-> n).
    cancel (&("m") # Int |-> m).
    cancel (&("finish") # Ptr |-> finish).
    cancel (&("tap") # Int |-> (tap + 1)).
    cancel (&("student") # Int |-> student).
    cancel (&("answer") # Int |-> Znth tap f 0).
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_water_queue_entail_wit_8_2 : water_queue_entail_wit_8_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH14 tap ltac:(lia)) as Hcurrent.
  assert (Hmaximum : forall k, 0 <= k < tap + 1 ->
      Znth k f 0 <= Znth tap f 0).
  { intros tap_index Hk. destruct (Z.eq_dec tap_index tap) as [Heq | Hneq].
    - subst tap_index. lia.
    - pose proof (PreH15 tap_index ltac:(lia)). lia. }
  Left.
  Exists f (tap + 1) student (Znth tap f 0) tap.
  split_pure_spatial.
  - cancel.
    cancel (&("water") # Ptr |-> water).
    cancel (&("n") # Int |-> n).
    cancel (&("m") # Int |-> m).
    cancel (&("finish") # Ptr |-> finish).
    cancel (&("tap") # Int |-> (tap + 1)).
    cancel (&("student") # Int |-> student).
    cancel (&("answer") # Int |-> Znth tap f 0).
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_water_queue_return_wit_1_split_goal_1 : water_queue_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply (water_prefix_result__final_result w m f answer).
  - lia.
  - lia.
  - intros i Hi. specialize (PreH14 i ltac:(lia)). lia.
  - replace (Zlength w) with n by lia. exact PreH20.
  - intros k_2 Hk. apply PreH16. lia.
  - right. exists k. split; [lia | exact PreH19].
Qed.

Lemma proof_of_water_queue_return_wit_1 : water_queue_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_water_queue_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_water_queue_return_wit_2_split_goal_1 : water_queue_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply (water_prefix_result__final_result w m f 0).
  - lia.
  - lia.
  - intros i Hi. specialize (PreH14 i ltac:(lia)). lia.
  - replace (Zlength w) with n by lia. exact PreH18.
  - intros k Hk. specialize (PreH16 k ltac:(lia)). lia.
  - left. reflexivity.
Qed.

Lemma proof_of_water_queue_return_wit_2 : water_queue_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_water_queue_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_water_queue_entail_wit_2_split_goal_1 : water_queue_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil in PreH1.
  destruct (Z_lt_dec k tap).
  - rewrite app_Znth1 by lia. apply PreH12. lia.
  - assert (k = tap) by lia. subst k.
    rewrite app_Znth2 by lia.
    replace (tap - Zlength z) with 0 by lia. rewrite Znth0_cons. reflexivity.
Qed.

Lemma proof_of_water_queue_entail_wit_2 : water_queue_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_water_queue_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_water_queue_entail_wit_5_1_split_goal_1 : water_queue_entail_wit_5_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z_lt_dec k tap).
  - specialize (PreH18 k ltac:(lia)). lia.
  - assert (k = tap) by lia. subst k. lia.
Qed.

Lemma proof_of_water_queue_entail_wit_5_1 : water_queue_entail_wit_5_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_water_queue_entail_wit_5_1_split_goal_1.
Qed.
