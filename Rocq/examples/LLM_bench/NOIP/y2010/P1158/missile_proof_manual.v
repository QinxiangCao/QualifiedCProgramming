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
From SimpleC.EE.LLM_bench.NOIP.y2010.P1158 Require Import missile_goal.
From SimpleC.EE.LLM_bench.NOIP.y2010.P1158 Require Import missile_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2010.P1158.missile_lib.
Local Open Scope sac.

Lemma proof_of_squared_distance_return_wit_1_split_goal_1 : squared_distance_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(nia).
  pose proof (Z.square_nonneg (x - center_x)).
  pose proof (Z.square_nonneg (y - center_y)).
  nia.
Qed.

Lemma proof_of_squared_distance_return_wit_1_split_goal_2 : squared_distance_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(unfold SquaredDistance; reflexivity).
Qed.

Lemma proof_of_squared_distance_return_wit_1 : squared_distance_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_squared_distance_return_wit_1_split_goal_1.
  - Goal_apply proof_of_squared_distance_return_wit_1_split_goal_2.
Qed.

Lemma proof_of_missile_interception_entail_wit_1_split_goal_1 : missile_interception_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto); lia.
Qed.

Lemma proof_of_missile_interception_entail_wit_1 : missile_interception_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_missile_interception_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_missile_interception_entail_wit_3 : missile_interception_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hradius : radius = bound + 1) by lia.
  subst radius.
  Exists zeroes 0 (bound + 1).
  split_pure_spatial.
  - rewrite IntArray.undef_seg_empty.
    sep_apply_l_atomic (IntArray.seg_to_full bucket 0 (bound + 1) zeroes).
    rewrite Z.mul_0_l, Z.add_0_r, Z.sub_0_r.
    cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + intros k Hk.
      rewrite PreH17 by lia.
      lia.
    + eapply missile_empty_buckets__initialization; [lia |].
      intros k Hk.
      apply PreH17.
      lia.
Qed.

Lemma proof_of_missile_interception_entail_wit_4_split_goal_1 : missile_interception_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  all: try solve [auto]; try lia.
  all: unfold MissileInput in PreH26.
  all: pose proof (PreH26 point ltac:(lia)) as Hinput; tauto.
Qed.

Lemma proof_of_missile_interception_entail_wit_4_split_goal_2 : missile_interception_entail_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  all: try solve [auto]; try lia.
Qed.

Lemma proof_of_missile_interception_entail_wit_4_split_goal_3 : missile_interception_entail_wit_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  all: try solve [auto]; try lia.
  all: unfold MissileInput in PreH26.
  all: pose proof (PreH26 point ltac:(lia)) as Hinput; tauto.
Qed.

Lemma proof_of_missile_interception_entail_wit_4_split_goal_4 : missile_interception_entail_wit_4_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  all: try solve [auto]; try lia.
Qed.

Lemma proof_of_missile_interception_entail_wit_4_split_goal_5 : missile_interception_entail_wit_4_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  all: try solve [auto]; try lia.
Qed.

Lemma proof_of_missile_interception_entail_wit_4_split_goal_6 : missile_interception_entail_wit_4_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  all: try solve [auto]; try lia.
Qed.

Lemma proof_of_missile_interception_entail_wit_4_split_goal_7 : missile_interception_entail_wit_4_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  all: try solve [auto]; try lia.
Qed.

Lemma proof_of_missile_interception_entail_wit_4_split_goal_8 : missile_interception_entail_wit_4_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  all: try solve [auto]; try lia.
Qed.

Lemma proof_of_missile_interception_entail_wit_4_split_goal_9 : missile_interception_entail_wit_4_split_goal_9.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  all: try solve [auto]; try lia.
Qed.

Lemma proof_of_missile_interception_entail_wit_4_split_goal_10 : missile_interception_entail_wit_4_split_goal_10.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  all: try solve [auto]; try lia.
Qed.

Lemma proof_of_missile_interception_entail_wit_4 : missile_interception_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_missile_interception_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_missile_interception_entail_wit_4_split_goal_2.
  - Goal_apply proof_of_missile_interception_entail_wit_4_split_goal_3.
  - Goal_apply proof_of_missile_interception_entail_wit_4_split_goal_4.
  - Goal_apply proof_of_missile_interception_entail_wit_4_split_goal_5.
  - Goal_apply proof_of_missile_interception_entail_wit_4_split_goal_6.
  - Goal_apply proof_of_missile_interception_entail_wit_4_split_goal_7.
  - Goal_apply proof_of_missile_interception_entail_wit_4_split_goal_8.
  - Goal_apply proof_of_missile_interception_entail_wit_4_split_goal_9.
  - Goal_apply proof_of_missile_interception_entail_wit_4_split_goal_10.
Qed.

Lemma proof_of_missile_interception_entail_wit_5_1_split_goal_1 : missile_interception_entail_wit_5_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth in PreH3.
  pose proof (missile_buckets_insert__histogram_transition xs ys
    x1 y1 x2 y2 point bound buckets first second
    PreH17 ltac:(lia) PreH20 PreH21 PreH24 PreH3 PreH28) as Hinsert.
  rewrite Z.max_r in Hinsert by lia.
  exact Hinsert.
Qed.

Lemma proof_of_missile_interception_entail_wit_5_1_split_goal_2 : missile_interception_entail_wit_5_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth in PreH3.
  destruct (Z.eq_dec first k) as [Heq | Hneq].
  - subst k. rewrite Znth_replace_Znth_Same by lia. lia.
  - rewrite Znth_replace_Znth_Diff by lia.
    apply PreH27. lia.
Qed.

Lemma proof_of_missile_interception_entail_wit_5_1 : missile_interception_entail_wit_5_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_missile_interception_entail_wit_5_1_split_goal_1.
  - Goal_apply proof_of_missile_interception_entail_wit_5_1_split_goal_2.
Qed.

Lemma proof_of_missile_interception_entail_wit_5_2_split_goal_1 : missile_interception_entail_wit_5_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (missile_buckets_insert__histogram_transition xs ys
    x1 y1 x2 y2 point bound buckets first second
    PreH17 ltac:(lia) PreH20 PreH21 PreH24 PreH3 PreH28) as Hinsert.
  rewrite Z.max_l in Hinsert by lia.
  rewrite replace_Znth_Znth in Hinsert.
  exact Hinsert.
Qed.

Lemma proof_of_missile_interception_entail_wit_5_2 : missile_interception_entail_wit_5_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_missile_interception_entail_wit_5_2_split_goal_1.
Qed.

Lemma proof_of_missile_interception_entail_wit_6_split_goal_1 : missile_interception_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hdistance : forall i, 0 <= i < Zlength xs ->
    SquaredDistance (Znth i xs 0) (Znth i ys 0) x1 y1 <= bound).
  { intros i Hi. unfold MissileInput in PreH20.
    pose proof (PreH20 i ltac:(lia)). tauto. }
  exact (proj2 (missile_scan_empty__initialization xs ys x1 y1 x2 y2 bound PreH7 Hdistance)).
Qed.

Lemma proof_of_missile_interception_entail_wit_6_split_goal_2 : missile_interception_entail_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hdistance : forall i, 0 <= i < Zlength xs ->
    SquaredDistance (Znth i xs 0) (Znth i ys 0) x1 y1 <= bound).
  { intros i Hi. unfold MissileInput in PreH20.
    pose proof (PreH20 i ltac:(lia)). tauto. }
  exact (proj1 (missile_scan_empty__initialization xs ys x1 y1 x2 y2 bound PreH7 Hdistance)).
Qed.

Lemma proof_of_missile_interception_entail_wit_6_split_goal_3 : missile_interception_entail_wit_6_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hpoint : point = n) by lia.
  subst point.
  exact PreH22.
Qed.

Lemma proof_of_missile_interception_entail_wit_6 : missile_interception_entail_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_missile_interception_entail_wit_6_split_goal_1.
  - Goal_apply proof_of_missile_interception_entail_wit_6_split_goal_2.
  - Goal_apply proof_of_missile_interception_entail_wit_6_split_goal_3.
Qed.

Lemma proof_of_missile_interception_entail_wit_7_1_split_goal_1 : missile_interception_entail_wit_7_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MissileInput in *.
  pose proof (missile_partial_step__scan_transitions xs ys x1 y1 x2 y2
    radius bound needed answer ltac:(lia) PreH21 PreH22) as Hstep.
  rewrite Z.min_r in Hstep by lia.
  replace (radius - 1 + 1) with radius by lia. exact Hstep.
Qed.

Lemma proof_of_missile_interception_entail_wit_7_1_split_goal_2 : missile_interception_entail_wit_7_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MissileInput in *.
  pose proof (missile_remaining_step__scan_transitions xs ys x1 y1 x2 y2
    n bound buckets radius needed PreH2 ltac:(lia) PreH20 PreH21) as Hstep.
  rewrite Z.max_r in Hstep by lia. exact Hstep.
Qed.

Lemma proof_of_missile_interception_entail_wit_7_1_split_goal_3 : missile_interception_entail_wit_7_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MissileInput in *.
  specialize (PreH19 radius ltac:(lia)). tauto.
Qed.

Lemma proof_of_missile_interception_entail_wit_7_1 : missile_interception_entail_wit_7_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_missile_interception_entail_wit_7_1_split_goal_1.
  - Goal_apply proof_of_missile_interception_entail_wit_7_1_split_goal_2.
  - Goal_apply proof_of_missile_interception_entail_wit_7_1_split_goal_3.
Qed.

Lemma proof_of_missile_interception_entail_wit_7_2_split_goal_1 : missile_interception_entail_wit_7_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MissileInput in *.
  pose proof (missile_partial_step__scan_transitions xs ys x1 y1 x2 y2
    radius bound needed answer ltac:(lia) PreH21 PreH22) as Hstep.
  rewrite Z.min_l in Hstep by lia.
  replace (radius - 1 + 1) with radius by lia. exact Hstep.
Qed.

Lemma proof_of_missile_interception_entail_wit_7_2_split_goal_2 : missile_interception_entail_wit_7_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MissileInput in *.
  pose proof (missile_remaining_step__scan_transitions xs ys x1 y1 x2 y2
    n bound buckets radius needed PreH2 ltac:(lia) PreH20 PreH21) as Hstep.
  rewrite Z.max_r in Hstep by lia. exact Hstep.
Qed.

Lemma proof_of_missile_interception_entail_wit_7_2_split_goal_3 : missile_interception_entail_wit_7_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MissileInput in *.
  specialize (PreH19 radius ltac:(lia)). tauto.
Qed.

Lemma proof_of_missile_interception_entail_wit_7_2 : missile_interception_entail_wit_7_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_missile_interception_entail_wit_7_2_split_goal_1.
  - Goal_apply proof_of_missile_interception_entail_wit_7_2_split_goal_2.
  - Goal_apply proof_of_missile_interception_entail_wit_7_2_split_goal_3.
Qed.

Lemma proof_of_missile_interception_entail_wit_7_3_split_goal_1 : missile_interception_entail_wit_7_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MissileInput in *.
  pose proof (missile_partial_step__scan_transitions xs ys x1 y1 x2 y2
    radius bound needed answer ltac:(lia) PreH21 PreH22) as Hstep.
  rewrite Z.min_r in Hstep by lia.
  replace (radius - 1 + 1) with radius by lia. exact Hstep.
Qed.

Lemma proof_of_missile_interception_entail_wit_7_3_split_goal_2 : missile_interception_entail_wit_7_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MissileInput in *.
  pose proof (missile_remaining_step__scan_transitions xs ys x1 y1 x2 y2
    n bound buckets radius needed PreH2 ltac:(lia) PreH20 PreH21) as Hstep.
  rewrite Z.max_l in Hstep by lia. exact Hstep.
Qed.

Lemma proof_of_missile_interception_entail_wit_7_3 : missile_interception_entail_wit_7_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_missile_interception_entail_wit_7_3_split_goal_1.
  - Goal_apply proof_of_missile_interception_entail_wit_7_3_split_goal_2.
Qed.

Lemma proof_of_missile_interception_entail_wit_7_4_split_goal_1 : missile_interception_entail_wit_7_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MissileInput in *.
  pose proof (missile_partial_step__scan_transitions xs ys x1 y1 x2 y2
    radius bound needed answer ltac:(lia) PreH21 PreH22) as Hstep.
  rewrite Z.min_l in Hstep by lia.
  replace (radius - 1 + 1) with radius by lia. exact Hstep.
Qed.

Lemma proof_of_missile_interception_entail_wit_7_4_split_goal_2 : missile_interception_entail_wit_7_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MissileInput in *.
  pose proof (missile_remaining_step__scan_transitions xs ys x1 y1 x2 y2
    n bound buckets radius needed PreH2 ltac:(lia) PreH20 PreH21) as Hstep.
  rewrite Z.max_l in Hstep by lia. exact Hstep.
Qed.

Lemma proof_of_missile_interception_entail_wit_7_4 : missile_interception_entail_wit_7_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_missile_interception_entail_wit_7_4_split_goal_1.
  - Goal_apply proof_of_missile_interception_entail_wit_7_4_split_goal_2.
Qed.

Lemma proof_of_missile_interception_return_wit_1_split_goal_1 : missile_interception_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hradius : radius = -1) by lia.
  rewrite Hradius in PreH20.
  replace (-1 + 1) with 0 in PreH20 by lia.
  eapply missile_partial_global__final_result; try eassumption.
  intros i Hi.
  assert (Hi' : 0 <= i < n) by (rewrite <- PreH3; exact Hi).
  unfold MissileInput in PreH16.
  exact (proj2 (proj1 (PreH16 i Hi'))).
Qed.

Lemma proof_of_missile_interception_return_wit_1 : missile_interception_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_missile_interception_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_missile_interception_partial_solve_wit_4_pure_split_goal_1 : missile_interception_partial_solve_wit_4_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MissileInput in PreH33.
  specialize (PreH33 point ltac:(lia)).
  dump_pre_spatial.
  tauto.
Qed.

Lemma proof_of_missile_interception_partial_solve_wit_4_pure_split_goal_2 : missile_interception_partial_solve_wit_4_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MissileInput in PreH33.
  specialize (PreH33 point ltac:(lia)).
  dump_pre_spatial.
  tauto.
Qed.

Lemma proof_of_missile_interception_partial_solve_wit_4_pure_split_goal_3 : missile_interception_partial_solve_wit_4_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MissileInput in PreH33.
  specialize (PreH33 point ltac:(lia)).
  dump_pre_spatial.
  tauto.
Qed.

Lemma proof_of_missile_interception_partial_solve_wit_4_pure_split_goal_4 : missile_interception_partial_solve_wit_4_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MissileInput in PreH33.
  specialize (PreH33 point ltac:(lia)).
  dump_pre_spatial.
  tauto.
Qed.

Lemma proof_of_missile_interception_partial_solve_wit_4_pure : missile_interception_partial_solve_wit_4_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_missile_interception_partial_solve_wit_4_pure_split_goal_1.
  - Goal_apply proof_of_missile_interception_partial_solve_wit_4_pure_split_goal_2.
  - Goal_apply proof_of_missile_interception_partial_solve_wit_4_pure_split_goal_3.
  - Goal_apply proof_of_missile_interception_partial_solve_wit_4_pure_split_goal_4.
Qed.

Lemma proof_of_missile_interception_partial_solve_wit_7_pure_split_goal_1 : missile_interception_partial_solve_wit_7_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MissileInput in PreH38.
  specialize (PreH38 point ltac:(lia)).
  dump_pre_spatial.
  tauto.
Qed.

Lemma proof_of_missile_interception_partial_solve_wit_7_pure_split_goal_2 : missile_interception_partial_solve_wit_7_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MissileInput in PreH38.
  specialize (PreH38 point ltac:(lia)).
  dump_pre_spatial.
  tauto.
Qed.

Lemma proof_of_missile_interception_partial_solve_wit_7_pure_split_goal_3 : missile_interception_partial_solve_wit_7_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MissileInput in PreH38.
  specialize (PreH38 point ltac:(lia)).
  dump_pre_spatial.
  tauto.
Qed.

Lemma proof_of_missile_interception_partial_solve_wit_7_pure_split_goal_4 : missile_interception_partial_solve_wit_7_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MissileInput in PreH38.
  specialize (PreH38 point ltac:(lia)).
  dump_pre_spatial.
  tauto.
Qed.

Lemma proof_of_missile_interception_partial_solve_wit_7_pure : missile_interception_partial_solve_wit_7_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_missile_interception_partial_solve_wit_7_pure_split_goal_1.
  - Goal_apply proof_of_missile_interception_partial_solve_wit_7_pure_split_goal_2.
  - Goal_apply proof_of_missile_interception_partial_solve_wit_7_pure_split_goal_3.
  - Goal_apply proof_of_missile_interception_partial_solve_wit_7_pure_split_goal_4.
Qed.

Lemma proof_of_missile_interception_entail_wit_2_split_goal_1 : missile_interception_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil in PreH1.
  destruct (Z_lt_dec k radius).
  - rewrite app_Znth1 by lia. apply PreH20. lia.
  - assert (k = radius) by lia. subst k.
    rewrite app_Znth2 by lia.
    replace (radius - Zlength zeroes) with 0 by lia. rewrite Znth0_cons. reflexivity.
Qed.

Lemma proof_of_missile_interception_entail_wit_2 : missile_interception_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_missile_interception_entail_wit_2_split_goal_1.
Qed.
