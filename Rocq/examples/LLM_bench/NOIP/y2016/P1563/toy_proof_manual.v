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
From SimpleC.EE.LLM_bench.NOIP.y2016.P1563 Require Import toy_goal.
From SimpleC.EE.LLM_bench.NOIP.y2016.P1563 Require Import toy_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2016.P1563.toy_lib.
Local Open Scope sac.

Lemma proof_of_toy_puzzle_safety_wit_4_split_goal_1 : toy_puzzle_safety_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold ToyInstructions in PreH13.
  specialize (PreH13 instruction ltac:(lia)).
  lia.
Qed.

Lemma proof_of_toy_puzzle_safety_wit_4_split_goal_2 : toy_puzzle_safety_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold ToyInstructions in PreH13.
  specialize (PreH13 instruction ltac:(lia)).
  lia.
Qed.

Lemma proof_of_toy_puzzle_safety_wit_4 : toy_puzzle_safety_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_toy_puzzle_safety_wit_4_split_goal_1.
  - Goal_apply proof_of_toy_puzzle_safety_wit_4_split_goal_2.
Qed.

Lemma proof_of_toy_puzzle_safety_wit_7_split_goal_1 : toy_puzzle_safety_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold ToyInstructions in PreH13.
  specialize (PreH13 instruction ltac:(lia)).
  lia.
Qed.

Lemma proof_of_toy_puzzle_safety_wit_7_split_goal_2 : toy_puzzle_safety_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold ToyInstructions in PreH13.
  specialize (PreH13 instruction ltac:(lia)).
  lia.
Qed.

Lemma proof_of_toy_puzzle_safety_wit_7 : toy_puzzle_safety_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_toy_puzzle_safety_wit_7_split_goal_1.
  - Goal_apply proof_of_toy_puzzle_safety_wit_7_split_goal_2.
Qed.

Lemma proof_of_toy_puzzle_entail_wit_1_split_goal_1 : toy_puzzle_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply toy_spec_zero__boundaries. lia.
Qed.

Lemma proof_of_toy_puzzle_entail_wit_1 : toy_puzzle_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_toy_puzzle_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_toy_puzzle_entail_wit_2_1_split_goal_1 : toy_puzzle_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH16 instruction ltac:(lia)) as [Hturn Hstep].
  pose proof (PreH15 position ltac:(lia)) as Hface.
  eapply toy_spec_append__journey_transition; [lia | exact PreH14 |].
  apply toy_move_clockwise_rem__journey_transition; lia.
Qed.

Lemma proof_of_toy_puzzle_entail_wit_2_1_split_goal_2 : toy_puzzle_entail_wit_2_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH16 instruction ltac:(lia)) as [Hturn Hstep].
  rewrite Z.rem_mod_nonneg by lia.
  pose proof (Z.mod_pos_bound (position + n - Znth instruction lengths 0) n ltac:(lia)).
  lia.
Qed.

Lemma proof_of_toy_puzzle_entail_wit_2_1_split_goal_3 : toy_puzzle_entail_wit_2_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH16 instruction ltac:(lia)) as [Hturn Hstep].
  rewrite Z.rem_mod_nonneg by lia.
  pose proof (Z.mod_pos_bound (position + n - Znth instruction lengths 0) n ltac:(lia)).
  lia.
Qed.

Lemma proof_of_toy_puzzle_entail_wit_2_1 : toy_puzzle_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_toy_puzzle_entail_wit_2_1_split_goal_1.
  - Goal_apply proof_of_toy_puzzle_entail_wit_2_1_split_goal_2.
  - Goal_apply proof_of_toy_puzzle_entail_wit_2_1_split_goal_3.
Qed.

Lemma proof_of_toy_puzzle_entail_wit_2_2_split_goal_1 : toy_puzzle_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH16 instruction ltac:(lia)) as [Hturn Hstep].
  pose proof (PreH15 position ltac:(lia)) as Hface.
  eapply toy_spec_append__journey_transition; [lia | exact PreH14 |].
  apply toy_move_counterclockwise_rem__journey_transition; lia.
Qed.

Lemma proof_of_toy_puzzle_entail_wit_2_2_split_goal_2 : toy_puzzle_entail_wit_2_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH16 instruction ltac:(lia)) as [Hturn Hstep].
  rewrite Z.rem_mod_nonneg by lia.
  pose proof (Z.mod_pos_bound (position + Znth instruction lengths 0) n ltac:(lia)).
  lia.
Qed.

Lemma proof_of_toy_puzzle_entail_wit_2_2_split_goal_3 : toy_puzzle_entail_wit_2_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH16 instruction ltac:(lia)) as [Hturn Hstep].
  rewrite Z.rem_mod_nonneg by lia.
  pose proof (Z.mod_pos_bound (position + Znth instruction lengths 0) n ltac:(lia)).
  lia.
Qed.

Lemma proof_of_toy_puzzle_entail_wit_2_2 : toy_puzzle_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_toy_puzzle_entail_wit_2_2_split_goal_1.
  - Goal_apply proof_of_toy_puzzle_entail_wit_2_2_split_goal_2.
  - Goal_apply proof_of_toy_puzzle_entail_wit_2_2_split_goal_3.
Qed.

Lemma proof_of_toy_puzzle_return_wit_1_split_goal_1 : toy_puzzle_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace m with instruction by lia. assumption.
Qed.

Lemma proof_of_toy_puzzle_return_wit_1 : toy_puzzle_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_toy_puzzle_return_wit_1_split_goal_1.
Qed.
