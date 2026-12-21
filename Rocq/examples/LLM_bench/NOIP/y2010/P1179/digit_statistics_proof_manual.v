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
From SimpleC.EE.LLM_bench.NOIP.y2010.P1179 Require Import digit_statistics_goal.
From SimpleC.EE.LLM_bench.NOIP.y2010.P1179 Require Import digit_statistics_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2010.P1179.digit_statistics_lib.
Local Open Scope sac.

Lemma proof_of_count_twos_entail_wit_1_split_goal_1 : count_twos_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
Qed.

Lemma proof_of_count_twos_entail_wit_1 : count_twos_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_twos_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_count_twos_entail_wit_2_1_split_goal_1 : count_twos_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.quot_div_nonneg by lia.
  rewrite Z.rem_mod_nonneg in PreH1 by lia.
  pose proof (decimal_twos_step__decimal_transitions x_2 ltac:(lia)) as Hstep.
  rewrite PreH1 in Hstep.
  change (DecimalTwos x_2 = 1 + DecimalTwos (x_2 / 10)) in Hstep.
  lia.
Qed.

Lemma proof_of_count_twos_entail_wit_2_1_split_goal_2 : count_twos_entail_wit_2_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.rem_mod_nonneg in PreH1 by lia.
  pose proof (decimal_twos_step__decimal_transitions x_2 ltac:(lia)) as Hstep.
  pose proof (decimal_twos_bounds__decimal_transitions x) as Hentry.
  pose proof (decimal_twos_bounds__decimal_transitions (x_2 / 10)) as Hrest.
  rewrite PreH1 in Hstep.
  change (DecimalTwos x_2 = 1 + DecimalTwos (x_2 / 10)) in Hstep.
  lia.
Qed.

Lemma proof_of_count_twos_entail_wit_2_1_split_goal_3 : count_twos_entail_wit_2_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Z.quot_div_nonneg by lia.
  all: apply Z.div_le_upper_bound; lia.
Qed.

Lemma proof_of_count_twos_entail_wit_2_1_split_goal_4 : count_twos_entail_wit_2_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Z.quot_div_nonneg by lia.
  all: apply Z.div_pos; lia.
Qed.

Lemma proof_of_count_twos_entail_wit_2_1 : count_twos_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_twos_entail_wit_2_1_split_goal_1.
  - Goal_apply proof_of_count_twos_entail_wit_2_1_split_goal_2.
  - Goal_apply proof_of_count_twos_entail_wit_2_1_split_goal_3.
  - Goal_apply proof_of_count_twos_entail_wit_2_1_split_goal_4.
Qed.

Lemma proof_of_count_twos_entail_wit_2_2_split_goal_1 : count_twos_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.quot_div_nonneg by lia.
  rewrite Z.rem_mod_nonneg in PreH1 by lia.
  pose proof (decimal_twos_step__decimal_transitions x_2 ltac:(lia)) as Hstep.
  assert (Hneq : Z.eqb (x_2 mod 10) 2 = false) by (apply Z.eqb_neq; exact PreH1).
  rewrite Hneq in Hstep.
  change (DecimalTwos x_2 = 0 + DecimalTwos (x_2 / 10)) in Hstep.
  lia.
Qed.

Lemma proof_of_count_twos_entail_wit_2_2_split_goal_2 : count_twos_entail_wit_2_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Z.quot_div_nonneg by lia.
  all: apply Z.div_le_upper_bound; lia.
Qed.

Lemma proof_of_count_twos_entail_wit_2_2_split_goal_3 : count_twos_entail_wit_2_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Z.quot_div_nonneg by lia.
  all: apply Z.div_pos; lia.
Qed.

Lemma proof_of_count_twos_entail_wit_2_2 : count_twos_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_twos_entail_wit_2_2_split_goal_1.
  - Goal_apply proof_of_count_twos_entail_wit_2_2_split_goal_2.
  - Goal_apply proof_of_count_twos_entail_wit_2_2_split_goal_3.
Qed.

Lemma proof_of_count_twos_return_wit_1_split_goal_1 : count_twos_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (x_2 = 0) by lia.
  subst x_2.
  rewrite decimal_twos_zero__initialization_exits in *.
  lia.
Qed.

Lemma proof_of_count_twos_return_wit_1 : count_twos_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_twos_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_digit_statistics_entail_wit_1_split_goal_1 : digit_statistics_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  apply digit_statistics_empty__initialization_exits.
Qed.

Lemma proof_of_digit_statistics_entail_wit_1 : digit_statistics_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_digit_statistics_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_digit_statistics_entail_wit_2_split_goal_1 : digit_statistics_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (value + 1 - 1) with value by lia.
  rewrite PreH1.
  apply digit_statistics_snoc__interval_transition; assumption.
Qed.

Lemma proof_of_digit_statistics_entail_wit_2 : digit_statistics_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_digit_statistics_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_digit_statistics_return_wit_1_split_goal_1 : digit_statistics_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  replace right with (value - 1) by lia.
  assumption.
Qed.

Lemma proof_of_digit_statistics_return_wit_1 : digit_statistics_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_digit_statistics_return_wit_1_split_goal_1.
Qed.
