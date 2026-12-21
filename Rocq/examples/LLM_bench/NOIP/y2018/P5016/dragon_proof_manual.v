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
From SimpleC.EE.LLM_bench.NOIP.y2018.P5016 Require Import dragon_goal.
From SimpleC.EE.LLM_bench.NOIP.y2018.P5016 Require Import dragon_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2018.P5016.dragon_lib.
Local Open Scope sac.

Lemma proof_of_llabs_return_wit_1_split_goal_1 : llabs_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto);
  change (x = Z.abs x);
  rewrite Z.abs_eq by lia; reflexivity.
Qed.

Lemma proof_of_llabs_return_wit_1 : llabs_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_llabs_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_llabs_return_wit_2_split_goal_1 : llabs_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto);
  change (-x = Z.abs x);
  rewrite Z.abs_neq by lia; reflexivity.
Qed.

Lemma proof_of_llabs_return_wit_2 : llabs_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_llabs_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_choose_camp_safety_wit_6_split_goal_1 : choose_camp_safety_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH14 i ltac:(lia)) as Hvalue.
  dump_pre_spatial.
  nia.
Qed.

Lemma proof_of_choose_camp_safety_wit_6_split_goal_2 : choose_camp_safety_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH14 i ltac:(lia)) as Hvalue.
  dump_pre_spatial.
  nia.
Qed.

Lemma proof_of_choose_camp_safety_wit_6 : choose_camp_safety_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_choose_camp_safety_wit_6_split_goal_1.
  - Goal_apply proof_of_choose_camp_safety_wit_6_split_goal_2.
Qed.

Lemma proof_of_choose_camp_entail_wit_1_split_goal_1 : choose_camp_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold PartialBalance; rewrite SumLib.ZRange.sum_Z_range_empty by lia; ring.
Qed.

Lemma proof_of_choose_camp_entail_wit_1 : choose_camp_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_choose_camp_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_choose_camp_entail_wit_2_split_goal_1 : choose_camp_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH15, <- PartialBalance_step__weighted_prefix by lia.
  pose proof (PartialBalance_bound__weighted_prefix s n middle
    first reinforcement (i + 1) ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(lia) PreH14 ltac:(lia)) as Hb.
  lia.
Qed.

Lemma proof_of_choose_camp_entail_wit_2_split_goal_2 : choose_camp_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH15, <- PartialBalance_step__weighted_prefix by lia.
  pose proof (PartialBalance_bound__weighted_prefix s n middle
    first reinforcement (i + 1) ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(lia) PreH14 ltac:(lia)) as Hb.
  lia.
Qed.

Lemma proof_of_choose_camp_entail_wit_2_split_goal_3 : choose_camp_entail_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH15, PartialBalance_step__weighted_prefix by lia.
  reflexivity.
Qed.

Lemma proof_of_choose_camp_entail_wit_2 : choose_camp_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_choose_camp_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_choose_camp_entail_wit_2_split_goal_2.
  - Goal_apply proof_of_choose_camp_entail_wit_2_split_goal_3.
Qed.

Lemma proof_of_choose_camp_entail_wit_3_split_goal_1 : choose_camp_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (2 - 1) with 1 by lia.
  apply LeastGapCamp_singleton__morale_search.
Qed.

Lemma proof_of_choose_camp_entail_wit_3_split_goal_2 : choose_camp_entail_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i = n + 1) by lia.
  rewrite (MoraleGap_signed_balance__morale_search s n middle first reinforcement available 1) by lia.
  rewrite <- Hi, <- PreH16. exact PreH1.
Qed.

Lemma proof_of_choose_camp_entail_wit_3_split_goal_3 : choose_camp_entail_wit_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH1.
  apply Z.abs_le. split; nia.
Qed.

Lemma proof_of_choose_camp_entail_wit_3_split_goal_4 : choose_camp_entail_wit_3_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_choose_camp_entail_wit_3_split_goal_5 : choose_camp_entail_wit_3_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i = n + 1) by lia.
  rewrite <- Hi. exact PreH16.
Qed.

Lemma proof_of_choose_camp_entail_wit_3 : choose_camp_entail_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_choose_camp_entail_wit_3_split_goal_1.
  - Goal_apply proof_of_choose_camp_entail_wit_3_split_goal_2.
  - Goal_apply proof_of_choose_camp_entail_wit_3_split_goal_3.
  - Goal_apply proof_of_choose_camp_entail_wit_3_split_goal_4.
  - Goal_apply proof_of_choose_camp_entail_wit_3_split_goal_5.
Qed.

Lemma proof_of_choose_camp_entail_wit_4_1_split_goal_1 : choose_camp_entail_wit_4_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (i + 1 - 1) with i by lia.
  apply (LeastGapCamp_extend_strict__morale_search s n middle first reinforcement available i answer); try assumption.
  rewrite (MoraleGap_signed_balance__morale_search s n middle first reinforcement available i) by lia.
  rewrite <- PreH18. rewrite <- PreH2, <- PreH23. exact PreH1.
Qed.

Lemma proof_of_choose_camp_entail_wit_4_1_split_goal_2 : choose_camp_entail_wit_4_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite (MoraleGap_signed_balance__morale_search s n middle first reinforcement available i) by lia.
  rewrite <- PreH18. exact PreH2.
Qed.

Lemma proof_of_choose_camp_entail_wit_4_1_split_goal_3 : choose_camp_entail_wit_4_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_choose_camp_entail_wit_4_1 : choose_camp_entail_wit_4_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_choose_camp_entail_wit_4_1_split_goal_1.
  - Goal_apply proof_of_choose_camp_entail_wit_4_1_split_goal_2.
  - Goal_apply proof_of_choose_camp_entail_wit_4_1_split_goal_3.
Qed.

Lemma proof_of_choose_camp_entail_wit_4_2_split_goal_1 : choose_camp_entail_wit_4_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (i + 1 - 1) with i by lia.
  apply (LeastGapCamp_extend_keep__morale_search s n middle first reinforcement available i answer); try assumption.
  rewrite (MoraleGap_signed_balance__morale_search s n middle first reinforcement available i) by lia.
  rewrite <- PreH18. rewrite <- PreH2, <- PreH23. lia.
Qed.

Lemma proof_of_choose_camp_entail_wit_4_2 : choose_camp_entail_wit_4_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_choose_camp_entail_wit_4_2_split_goal_1.
Qed.

Lemma proof_of_choose_camp_return_wit_1_split_goal_1 : choose_camp_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hend : i - 1 = n) by lia.
  rewrite Hend in PreH22. exact PreH22.
Qed.

Lemma proof_of_choose_camp_return_wit_1 : choose_camp_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_choose_camp_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_choose_camp_safety_wit_7_split_goal_1 : choose_camp_safety_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH14 i ltac:(lia)) as Hvalue.
  dump_pre_spatial.
  nia.
Qed.

Lemma proof_of_choose_camp_safety_wit_7_split_goal_2 : choose_camp_safety_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH14 i ltac:(lia)) as Hvalue.
  dump_pre_spatial.
  nia.
Qed.

Lemma proof_of_choose_camp_safety_wit_7 : choose_camp_safety_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_choose_camp_safety_wit_7_split_goal_1.
  - Goal_apply proof_of_choose_camp_safety_wit_7_split_goal_2.
Qed.
