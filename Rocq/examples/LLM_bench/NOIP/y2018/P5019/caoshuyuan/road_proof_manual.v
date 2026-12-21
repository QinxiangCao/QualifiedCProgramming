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
From SimpleC.EE.LLM_bench.NOIP.y2018.P5019.caoshuyuan Require Import road_goal.
From SimpleC.EE.LLM_bench.NOIP.y2018.P5019.caoshuyuan Require Import road_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2018.P5019.caoshuyuan.road_lib.
Local Open Scope sac.

Lemma proof_of_minimum_days_safety_wit_5_split_goal_1 : minimum_days_safety_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  all: dump_pre_spatial.
  all: assert (Hi : 0 <= i < n) by lia.
  all: assert (Hprev : 0 <= i - 1 < n) by lia.
  all: pose proof (PreH8 i Hi) as Hdepth.
  all: pose proof (PreH8 (i - 1) Hprev) as Hprevious.
  all: lia.
Qed.

Lemma proof_of_minimum_days_safety_wit_5_split_goal_2 : minimum_days_safety_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  all: dump_pre_spatial; lia.
Qed.

Lemma proof_of_minimum_days_safety_wit_5 : minimum_days_safety_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_minimum_days_safety_wit_5_split_goal_1.
  - Goal_apply proof_of_minimum_days_safety_wit_5_split_goal_2.
Qed.

Lemma proof_of_minimum_days_safety_wit_6_split_goal_1 : minimum_days_safety_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  all: dump_pre_spatial.
  all: assert (Hi : 0 <= i < n) by lia.
  all: assert (Hprev : 0 <= i - 1 < n) by lia.
  all: pose proof (PreH8 i Hi) as Hdepth.
  all: pose proof (PreH8 (i - 1) Hprev) as Hprevious.
  all: lia.
Qed.

Lemma proof_of_minimum_days_safety_wit_6_split_goal_2 : minimum_days_safety_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  all: dump_pre_spatial; lia.
Qed.

Lemma proof_of_minimum_days_safety_wit_6 : minimum_days_safety_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_minimum_days_safety_wit_6_split_goal_1.
  - Goal_apply proof_of_minimum_days_safety_wit_6_split_goal_2.
Qed.

Lemma proof_of_minimum_days_entail_wit_1_split_goal_1 : minimum_days_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH4 0 ltac:(lia)) as Hzero.
  replace 1 with (0 + 1) by lia.
  rewrite (sublist_single 0 0 l) by lia.
  unfold RoadPotential. cbn [combine map fst snd sum fold_right].
  rewrite Z.sub_0_r, Z.max_r by lia. lia.
Qed.

Lemma proof_of_minimum_days_entail_wit_1_split_goal_2 : minimum_days_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH4 0 ltac:(lia)) as Hzero. lia.
Qed.

Lemma proof_of_minimum_days_entail_wit_1_split_goal_3 : minimum_days_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH4 0 ltac:(lia)) as Hzero. lia.
Qed.

Lemma proof_of_minimum_days_entail_wit_1 : minimum_days_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_minimum_days_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_minimum_days_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_minimum_days_entail_wit_1_split_goal_3.
Qed.

Lemma proof_of_minimum_days_entail_wit_2_1_split_goal_1 : minimum_days_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite road_potential_prefix_step__prefix_potential by lia.
  rewrite Z.max_r by lia. lia.
Qed.

Lemma proof_of_minimum_days_entail_wit_2_1_split_goal_2 : minimum_days_entail_wit_2_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH8 i ltac:(lia)) as Hi.
  pose proof (PreH8 (i - 1) ltac:(lia)) as Hprev. lia.
Qed.

Lemma proof_of_minimum_days_entail_wit_2_1 : minimum_days_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_minimum_days_entail_wit_2_1_split_goal_1.
  - Goal_apply proof_of_minimum_days_entail_wit_2_1_split_goal_2.
Qed.

Lemma proof_of_minimum_days_entail_wit_2_2_split_goal_1 : minimum_days_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite road_potential_prefix_step__prefix_potential by lia.
  rewrite Z.max_l by lia. lia.
Qed.

Lemma proof_of_minimum_days_entail_wit_2_2 : minimum_days_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_minimum_days_entail_wit_2_2_split_goal_1.
Qed.

Lemma proof_of_minimum_days_return_wit_1_split_goal_1 : minimum_days_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi: i=Zlength l) by lia.
  rewrite Hi in PreH10. unfold sublist in PreH10.
  rewrite Zlength_correct, Nat2Z.id, firstn_all in PreH10.
  rewrite PreH10. apply road_minimum_potential__minimum_schedule.
  assert (Hpoint: forall j, 0<=j<Zlength l -> 0<=Znth j l 0).
  { intros j Hj. exact (proj1 (PreH7 j ltac:(lia))). }
  clear -Hpoint. induction l as [|x xs IH]; [constructor|].
  constructor.
  - specialize (Hpoint 0 ltac:(rewrite Zlength_cons; pose proof (Zlength_nonneg xs); lia)).
    rewrite Znth0_cons in Hpoint. exact Hpoint.
  - apply IH. intros j Hj.
    specialize (Hpoint (j+1) ltac:(rewrite Zlength_cons; lia)).
    rewrite Znth_cons in Hpoint by lia.
    replace (j+1-1) with j in Hpoint by lia. exact Hpoint.
Qed.

Lemma proof_of_minimum_days_return_wit_1 : minimum_days_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_minimum_days_return_wit_1_split_goal_1.
Qed.
