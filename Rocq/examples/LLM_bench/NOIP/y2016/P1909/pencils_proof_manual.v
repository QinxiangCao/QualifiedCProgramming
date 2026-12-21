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
From SimpleC.EE.LLM_bench.NOIP.y2016.P1909 Require Import pencils_goal.
From SimpleC.EE.LLM_bench.NOIP.y2016.P1909 Require Import pencils_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2016.P1909.pencils_lib.
Local Open Scope sac.

Lemma proof_of_package_cost_safety_wit_5_split_goal_1 : package_cost_safety_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (package_product_range__package n quantity price ltac:(lia) ltac:(lia) ltac:(lia)).
  lia.
Qed.

Lemma proof_of_package_cost_safety_wit_5_split_goal_2 : package_cost_safety_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (package_product_range__package n quantity price ltac:(lia) ltac:(lia) ltac:(lia)).
  lia.
Qed.

Lemma proof_of_package_cost_safety_wit_5 : package_cost_safety_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_package_cost_safety_wit_5_split_goal_1.
  - Goal_apply proof_of_package_cost_safety_wit_5_split_goal_2.
Qed.

Lemma proof_of_package_cost_return_wit_1_split_goal_1 : package_cost_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply package_minimum_ceil__package; lia.
Qed.

Lemma proof_of_package_cost_return_wit_1 : package_cost_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_package_cost_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_buy_pencils_return_wit_1_split_goal_1 : buy_pencils_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply (buying_pencils_of_minima__selection n q1 p1
    q2 p2 q3 p3 retval retval_2 retval_3 retval_3);
    eauto; lia.
Qed.

Lemma proof_of_buy_pencils_return_wit_1 : buy_pencils_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_buy_pencils_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_buy_pencils_return_wit_2_split_goal_1 : buy_pencils_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply (buying_pencils_of_minima__selection n q1 p1
    q2 p2 q3 p3 retval retval_2 retval_3 retval_3);
    eauto; lia.
Qed.

Lemma proof_of_buy_pencils_return_wit_2 : buy_pencils_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_buy_pencils_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_buy_pencils_return_wit_3_split_goal_1 : buy_pencils_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply (buying_pencils_of_minima__selection n q1 p1
    q2 p2 q3 p3 retval retval_2 retval_3 retval_2);
    eauto; lia.
Qed.

Lemma proof_of_buy_pencils_return_wit_3 : buy_pencils_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_buy_pencils_return_wit_3_split_goal_1.
Qed.

Lemma proof_of_buy_pencils_return_wit_4_split_goal_1 : buy_pencils_return_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply (buying_pencils_of_minima__selection n q1 p1
    q2 p2 q3 p3 retval retval_2 retval_3 retval);
    eauto; lia.
Qed.

Lemma proof_of_buy_pencils_return_wit_4 : buy_pencils_return_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_buy_pencils_return_wit_4_split_goal_1.
Qed.
