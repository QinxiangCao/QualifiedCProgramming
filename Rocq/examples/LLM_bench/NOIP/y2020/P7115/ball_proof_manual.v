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
From SimpleC.EE.LLM_bench.NOIP.y2020.P7115 Require Import ball_c_program ball_goal.
From SimpleC.EE.LLM_bench.NOIP.y2020.P7115 Require Import ball_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2020.P7115.ball_lib.
Local Open Scope sac.

Lemma proof_of_move_ball_safety_wit_7_split_goal_1 : move_ball_safety_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (dump_pre_spatial; unfold BallLogCapacity in *; int_auto).
Qed.

Lemma proof_of_move_ball_safety_wit_7_split_goal_2 : move_ball_safety_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (dump_pre_spatial; unfold BallLogCapacity in *; int_auto).
Qed.

Lemma proof_of_move_ball_safety_wit_7 : move_ball_safety_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_move_ball_safety_wit_7_split_goal_1.
  - Goal_apply proof_of_move_ball_safety_wit_7_split_goal_2.
Qed.

Lemma proof_of_move_ball_entail_wit_1_split_goal_1 : move_ball_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || auto).
  rewrite Znth_replace_Znth_Diff by (unfold BallStorage in PreH10; lia); lia.
Qed.

Lemma proof_of_move_ball_entail_wit_1_split_goal_2 : move_ball_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || auto).
  rewrite Znth_replace_Znth_Diff by (unfold BallStorage in PreH10; lia); lia.
Qed.

Lemma proof_of_move_ball_entail_wit_1_split_goal_3 : move_ball_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || auto).
  rewrite Znth_replace_Znth_Same by (unfold BallStorage in PreH10; lia); lia.
Qed.

Lemma proof_of_move_ball_entail_wit_1_split_goal_4 : move_ball_entail_wit_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || auto).
  rewrite Znth_replace_Znth_Same by (unfold BallStorage in PreH10; lia); lia.
Qed.

Lemma proof_of_move_ball_entail_wit_1_split_goal_5 : move_ball_entail_wit_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || auto).
  rewrite Znth_replace_Znth_Diff by (unfold BallStorage in PreH10; lia); lia.
Qed.

Lemma proof_of_move_ball_entail_wit_1_split_goal_6 : move_ball_entail_wit_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || auto).
  rewrite Znth_replace_Znth_Same by (unfold BallStorage in PreH10; lia); lia.
Qed.

Lemma proof_of_move_ball_entail_wit_1 : move_ball_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_move_ball_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_move_ball_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_move_ball_entail_wit_1_split_goal_3.
  - Goal_apply proof_of_move_ball_entail_wit_1_split_goal_4.
  - Goal_apply proof_of_move_ball_entail_wit_1_split_goal_5.
  - Goal_apply proof_of_move_ball_entail_wit_1_split_goal_6.
Qed.

Lemma proof_of_move_ball_return_wit_1_split_goal_1 : move_ball_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || auto).
  pose proof (ball_log_pair_write__move_core log0 k src dst inhabitant PreH21 ltac:(lia) PreH22) as HH.
  cbn zeta in HH. destruct HH as (Hl & Hr & Hp & Hprefix & Hlog). auto.
Qed.

Lemma proof_of_move_ball_return_wit_1_split_goal_2 : move_ball_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || auto).
  pose proof (ball_log_pair_write__move_core log0 k src dst inhabitant PreH21 ltac:(lia) PreH22) as HH.
  cbn zeta in HH. destruct HH as (Hl & Hr & Hp & Hprefix & Hlog). auto.
Qed.

Lemma proof_of_move_ball_return_wit_1_split_goal_3 : move_ball_return_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || auto).
  pose proof (ball_log_pair_write__move_core log0 k src dst inhabitant PreH21 ltac:(lia) PreH22) as HH.
  cbn zeta in HH. destruct HH as (Hl & Hr & Hp & Hprefix & Hlog). auto.
Qed.

Lemma proof_of_move_ball_return_wit_1_split_goal_4 : move_ball_return_wit_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || auto).
  pose proof (ball_log_pair_write__move_core log0 k src dst inhabitant PreH21 ltac:(lia) PreH22) as HH.
  cbn zeta in HH. destruct HH as (Hl & Hr & Hp & Hprefix & Hlog). auto.
Qed.

Lemma proof_of_move_ball_return_wit_1_split_goal_5 : move_ball_return_wit_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || auto).
  pose proof (ball_log_pair_write__move_core log0 k src dst inhabitant PreH21 ltac:(lia) PreH22) as HH.
  cbn zeta in HH. destruct HH as (Hl & Hr & Hp & Hprefix & Hlog). auto.
Qed.

Lemma proof_of_move_ball_return_wit_1_split_goal_6 : move_ball_return_wit_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || auto).
  rewrite PreH15, PreH16.
  apply ball_stack_update__move_core; auto; lia.
Qed.

Lemma proof_of_move_ball_return_wit_1_split_goal_7 : move_ball_return_wit_1_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || auto).
  rewrite PreH16.
  apply ball_storage_update__move_core; auto; lia.
Qed.

Lemma proof_of_move_ball_return_wit_1_split_goal_8 : move_ball_return_wit_1_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || auto).
  rewrite PreH16. reflexivity.
Qed.

Lemma proof_of_move_ball_return_wit_1 : move_ball_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_move_ball_return_wit_1_split_goal_1.
  - Goal_apply proof_of_move_ball_return_wit_1_split_goal_2.
  - Goal_apply proof_of_move_ball_return_wit_1_split_goal_3.
  - Goal_apply proof_of_move_ball_return_wit_1_split_goal_4.
  - Goal_apply proof_of_move_ball_return_wit_1_split_goal_5.
  - Goal_apply proof_of_move_ball_return_wit_1_split_goal_6.
  - Goal_apply proof_of_move_ball_return_wit_1_split_goal_7.
  - Goal_apply proof_of_move_ball_return_wit_1_split_goal_8.
Qed.

Lemma proof_of_separate_pair_entail_wit_1_split_goal_1 : separate_pair_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: reflexivity.
Qed.

Lemma proof_of_separate_pair_entail_wit_1_split_goal_2 : separate_pair_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: reflexivity.
Qed.

Lemma proof_of_separate_pair_entail_wit_1 : separate_pair_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_separate_pair_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_separate_pair_entail_wit_1_split_goal_2.
Qed.

Lemma proof_of_separate_pair_entail_wit_2_split_goal_1 : separate_pair_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: apply ball_zeros_append__mark_initialization; lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_2_split_goal_2 : separate_pair_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: apply ball_zeros_append__mark_initialization; lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_2 : separate_pair_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_separate_pair_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_separate_pair_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_separate_pair_entail_wit_3_split_goal_1 : separate_pair_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold BallSideCount, sublist; reflexivity.
Qed.

Lemma proof_of_separate_pair_entail_wit_3_split_goal_2 : separate_pair_entail_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: f_equal; lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_3_split_goal_3 : separate_pair_entail_wit_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: f_equal; lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_3 : separate_pair_entail_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_separate_pair_entail_wit_3_split_goal_1.
  - Goal_apply proof_of_separate_pair_entail_wit_3_split_goal_2.
  - Goal_apply proof_of_separate_pair_entail_wit_3_split_goal_3.
Qed.

Lemma proof_of_separate_pair_entail_wit_4_1_split_goal_1 : separate_pair_entail_wit_4_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_stack_observe__threshold_count b0 h0 x m i inhabitant PreH19 ltac:(lia) PreH20 ltac:(lia) ltac:(lia)) as [Hxlen Hxobs].
  pose proof (ball_stack_observe__threshold_count b0 h0 y m i inhabitant PreH19 ltac:(lia) PreH21 ltac:(lia) ltac:(lia)) as [Hylen Hyobs].
  rewrite (ball_side_count_snoc__threshold_count middle (Znth x (BallStacks b0 h0) (@nil Z)) i) by lia.
  rewrite (ball_side_count_snoc__threshold_count middle (Znth y (BallStacks b0 h0) (@nil Z)) i) by lia.
  rewrite Hxobs, Hyobs.
  destruct (Z.leb (Znth i (Znth x b0 inhabitant) 0) middle) eqn:Hx;
  destruct (Z.leb (Znth i (Znth y b0 inhabitant) 0) middle) eqn:Hy;
  apply Z.leb_le in Hx || apply Z.leb_gt in Hx;
  apply Z.leb_le in Hy || apply Z.leb_gt in Hy;
  lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_4_1 : separate_pair_entail_wit_4_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_separate_pair_entail_wit_4_1_split_goal_1.
Qed.

Lemma proof_of_separate_pair_entail_wit_4_2_split_goal_1 : separate_pair_entail_wit_4_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_stack_observe__threshold_count b0 h0 x m i inhabitant PreH19 ltac:(lia) PreH20 ltac:(lia) ltac:(lia)) as [Hxlen Hxobs].
  pose proof (ball_stack_observe__threshold_count b0 h0 y m i inhabitant PreH19 ltac:(lia) PreH21 ltac:(lia) ltac:(lia)) as [Hylen Hyobs].
  rewrite (ball_side_count_snoc__threshold_count middle (Znth x (BallStacks b0 h0) (@nil Z)) i) by lia.
  rewrite (ball_side_count_snoc__threshold_count middle (Znth y (BallStacks b0 h0) (@nil Z)) i) by lia.
  rewrite Hxobs, Hyobs.
  destruct (Z.leb (Znth i (Znth x b0 inhabitant) 0) middle) eqn:Hx;
  destruct (Z.leb (Znth i (Znth y b0 inhabitant) 0) middle) eqn:Hy;
  apply Z.leb_le in Hx || apply Z.leb_gt in Hx;
  apply Z.leb_le in Hy || apply Z.leb_gt in Hy;
  lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_4_2 : separate_pair_entail_wit_4_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_separate_pair_entail_wit_4_2_split_goal_1.
Qed.

Lemma proof_of_separate_pair_entail_wit_4_3_split_goal_1 : separate_pair_entail_wit_4_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_stack_observe__threshold_count b0 h0 x m i inhabitant PreH19 ltac:(lia) PreH20 ltac:(lia) ltac:(lia)) as [Hxlen Hxobs].
  pose proof (ball_stack_observe__threshold_count b0 h0 y m i inhabitant PreH19 ltac:(lia) PreH21 ltac:(lia) ltac:(lia)) as [Hylen Hyobs].
  rewrite (ball_side_count_snoc__threshold_count middle (Znth x (BallStacks b0 h0) (@nil Z)) i) by lia.
  rewrite (ball_side_count_snoc__threshold_count middle (Znth y (BallStacks b0 h0) (@nil Z)) i) by lia.
  rewrite Hxobs, Hyobs.
  destruct (Z.leb (Znth i (Znth x b0 inhabitant) 0) middle) eqn:Hx;
  destruct (Z.leb (Znth i (Znth y b0 inhabitant) 0) middle) eqn:Hy;
  apply Z.leb_le in Hx || apply Z.leb_gt in Hx;
  apply Z.leb_le in Hy || apply Z.leb_gt in Hy;
  lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_4_3 : separate_pair_entail_wit_4_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_separate_pair_entail_wit_4_3_split_goal_1.
Qed.

Lemma proof_of_separate_pair_entail_wit_4_4_split_goal_1 : separate_pair_entail_wit_4_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_stack_observe__threshold_count b0 h0 x m i inhabitant PreH19 ltac:(lia) PreH20 ltac:(lia) ltac:(lia)) as [Hxlen Hxobs].
  pose proof (ball_stack_observe__threshold_count b0 h0 y m i inhabitant PreH19 ltac:(lia) PreH21 ltac:(lia) ltac:(lia)) as [Hylen Hyobs].
  rewrite (ball_side_count_snoc__threshold_count middle (Znth x (BallStacks b0 h0) (@nil Z)) i) by lia.
  rewrite (ball_side_count_snoc__threshold_count middle (Znth y (BallStacks b0 h0) (@nil Z)) i) by lia.
  rewrite Hxobs, Hyobs.
  destruct (Z.leb (Znth i (Znth x b0 inhabitant) 0) middle) eqn:Hx;
  destruct (Z.leb (Znth i (Znth y b0 inhabitant) 0) middle) eqn:Hy;
  apply Z.leb_le in Hx || apply Z.leb_gt in Hx;
  apply Z.leb_le in Hy || apply Z.leb_gt in Hy;
  lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_4_4 : separate_pair_entail_wit_4_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_separate_pair_entail_wit_4_4_split_goal_1.
Qed.

Lemma proof_of_separate_pair_entail_wit_5_1_split_goal_1 : separate_pair_entail_wit_5_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply ball_zero_marked__choose_side.
Qed.

Lemma proof_of_separate_pair_entail_wit_5_1_split_goal_2 : separate_pair_entail_wit_5_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  change (0 = Z.min m 0). lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_5_1_split_goal_3 : separate_pair_entail_wit_5_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: reflexivity.
Qed.

Lemma proof_of_separate_pair_entail_wit_5_1_split_goal_4 : separate_pair_entail_wit_5_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i = m) by lia.
  assert (Hx : Zlength (Znth x (BallStacks b0 h0) (@nil Z)) = m).
  { eapply ball_stack_length__choose_side; eauto; lia. }
  assert (Hy : Zlength (Znth y (BallStacks b0 h0) (@nil Z)) = m).
  { eapply ball_stack_length__choose_side; eauto; lia. }
  subst i.
  rewrite (sublist_self (Znth x (BallStacks b0 h0) (@nil Z)) m ltac:(lia)),
          (sublist_self (Znth y (BallStacks b0 h0) (@nil Z)) m ltac:(lia)) in PreH24.
  eapply ball_chosen_majority__choose_side; [exact Hx|exact Hy|exact PreH24|].
  left. split; lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_5_1_split_goal_5 : separate_pair_entail_wit_5_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i = m) by lia.
  assert (Hx : Zlength (Znth x (BallStacks b0 h0) (@nil Z)) = m).
  { eapply ball_stack_length__choose_side; eauto; lia. }
  assert (Hy : Zlength (Znth y (BallStacks b0 h0) (@nil Z)) = m).
  { eapply ball_stack_length__choose_side; eauto; lia. }
  subst i.
  rewrite (sublist_self (Znth x (BallStacks b0 h0) (@nil Z)) m ltac:(lia)),
          (sublist_self (Znth y (BallStacks b0 h0) (@nil Z)) m ltac:(lia)) in PreH24.
  exact PreH24.
Qed.

Lemma proof_of_separate_pair_entail_wit_5_1 : separate_pair_entail_wit_5_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_separate_pair_entail_wit_5_1_split_goal_1.
  - Goal_apply proof_of_separate_pair_entail_wit_5_1_split_goal_2.
  - Goal_apply proof_of_separate_pair_entail_wit_5_1_split_goal_3.
  - Goal_apply proof_of_separate_pair_entail_wit_5_1_split_goal_4.
  - Goal_apply proof_of_separate_pair_entail_wit_5_1_split_goal_5.
Qed.

Lemma proof_of_separate_pair_entail_wit_5_2_split_goal_1 : separate_pair_entail_wit_5_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply ball_zero_marked__choose_side.
Qed.

Lemma proof_of_separate_pair_entail_wit_5_2_split_goal_2 : separate_pair_entail_wit_5_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  change (0 = Z.min m 0). lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_5_2_split_goal_3 : separate_pair_entail_wit_5_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: reflexivity.
Qed.

Lemma proof_of_separate_pair_entail_wit_5_2_split_goal_4 : separate_pair_entail_wit_5_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i = m) by lia.
  assert (Hx : Zlength (Znth x (BallStacks b0 h0) (@nil Z)) = m).
  { eapply ball_stack_length__choose_side; eauto; lia. }
  assert (Hy : Zlength (Znth y (BallStacks b0 h0) (@nil Z)) = m).
  { eapply ball_stack_length__choose_side; eauto; lia. }
  subst i.
  rewrite (sublist_self (Znth x (BallStacks b0 h0) (@nil Z)) m ltac:(lia)),
          (sublist_self (Znth y (BallStacks b0 h0) (@nil Z)) m ltac:(lia)) in PreH24.
  eapply ball_chosen_majority__choose_side; [exact Hx|exact Hy|exact PreH24|].
  right. split; lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_5_2_split_goal_5 : separate_pair_entail_wit_5_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i = m) by lia.
  assert (Hx : Zlength (Znth x (BallStacks b0 h0) (@nil Z)) = m).
  { eapply ball_stack_length__choose_side; eauto; lia. }
  assert (Hy : Zlength (Znth y (BallStacks b0 h0) (@nil Z)) = m).
  { eapply ball_stack_length__choose_side; eauto; lia. }
  subst i.
  rewrite (sublist_self (Znth x (BallStacks b0 h0) (@nil Z)) m ltac:(lia)),
          (sublist_self (Znth y (BallStacks b0 h0) (@nil Z)) m ltac:(lia)) in PreH24.
  exact PreH24.
Qed.

Lemma proof_of_separate_pair_entail_wit_5_2 : separate_pair_entail_wit_5_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_separate_pair_entail_wit_5_2_split_goal_1.
  - Goal_apply proof_of_separate_pair_entail_wit_5_2_split_goal_2.
  - Goal_apply proof_of_separate_pair_entail_wit_5_2_split_goal_3.
  - Goal_apply proof_of_separate_pair_entail_wit_5_2_split_goal_4.
  - Goal_apply proof_of_separate_pair_entail_wit_5_2_split_goal_5.
Qed.

Lemma proof_of_separate_pair_entail_wit_6_1_split_goal_1 : separate_pair_entail_wit_6_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_stack_access__mark_x b0 h0 x m i inhabitant
    PreH20 ltac:(lia) PreH21 ltac:(lia) ltac:(lia)) as [Hlen Hread].
  rewrite PreH27 in PreH37.
  apply ball_mark_prefix_step__mark_x; [lia|exact PreH37|].
  rewrite Hread. left. split; lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_6_1_split_goal_2 : separate_pair_entail_wit_6_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_stack_access__mark_x b0 h0 x m i inhabitant
    PreH20 ltac:(lia) PreH21 ltac:(lia) ltac:(lia)) as [Hlen Hread].
  pose proof (ball_prefix_chosen__mark_x middle side
    (Znth x (BallStacks b0 h0) (@nil Z)) i ltac:(lia)) as Hstep.
  rewrite Hread in Hstep.
  assert (Hs : side = 1) by lia.
  rewrite Hs in Hstep, PreH36. simpl in Hstep.
  assert (Hb : Z.leb (Znth i (Znth x b0 inhabitant) 0) middle = true) by (apply Z.leb_le; lia).
  rewrite Hb in Hstep.
  rewrite Hstep. apply ball_min_succ__mark_x; lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_6_1_split_goal_3 : separate_pair_entail_wit_6_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_mark_sum_step__mark_x middle side i
    (Znth x (BallStacks b0 h0) (@nil Z)) mx ltac:(lia) PreH37).
  lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_6_1 : separate_pair_entail_wit_6_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_separate_pair_entail_wit_6_1_split_goal_1.
  - Goal_apply proof_of_separate_pair_entail_wit_6_1_split_goal_2.
  - Goal_apply proof_of_separate_pair_entail_wit_6_1_split_goal_3.
Qed.

Lemma proof_of_separate_pair_entail_wit_6_2_split_goal_1 : separate_pair_entail_wit_6_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_stack_access__mark_x b0 h0 x m i inhabitant
    PreH20 ltac:(lia) PreH21 ltac:(lia) ltac:(lia)) as [Hlen Hread].
  rewrite PreH27 in PreH37.
  apply ball_mark_prefix_step__mark_x; [lia|exact PreH37|].
  rewrite Hread. right. split; lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_6_2_split_goal_2 : separate_pair_entail_wit_6_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_stack_access__mark_x b0 h0 x m i inhabitant
    PreH20 ltac:(lia) PreH21 ltac:(lia) ltac:(lia)) as [Hlen Hread].
  pose proof (ball_prefix_chosen__mark_x middle side
    (Znth x (BallStacks b0 h0) (@nil Z)) i ltac:(lia)) as Hstep.
  rewrite Hread in Hstep.
  assert (Hs : side = 0) by lia.
  rewrite Hs in Hstep, PreH36. simpl in Hstep.
  assert (Hb : Z.leb (Znth i (Znth x b0 inhabitant) 0) middle = false) by (apply Z.leb_gt; lia).
  rewrite Hb in Hstep.
  rewrite Hstep. apply ball_min_succ__mark_x; lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_6_2_split_goal_3 : separate_pair_entail_wit_6_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_mark_sum_step__mark_x middle side i
    (Znth x (BallStacks b0 h0) (@nil Z)) mx ltac:(lia) PreH37).
  lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_6_2 : separate_pair_entail_wit_6_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_separate_pair_entail_wit_6_2_split_goal_1.
  - Goal_apply proof_of_separate_pair_entail_wit_6_2_split_goal_2.
  - Goal_apply proof_of_separate_pair_entail_wit_6_2_split_goal_3.
Qed.

Lemma proof_of_separate_pair_entail_wit_6_3_split_goal_1 : separate_pair_entail_wit_6_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH27 in PreH37.
  eapply ball_mark_skip__mark_x; [lia|exact PreH37].
Qed.

Lemma proof_of_separate_pair_entail_wit_6_3_split_goal_2 : separate_pair_entail_wit_6_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_stack_access__mark_x b0 h0 x m i inhabitant
    PreH20 ltac:(lia) PreH21 ltac:(lia) ltac:(lia)) as [Hlen Hread].
  pose proof (ball_prefix_chosen__mark_x middle side
    (Znth x (BallStacks b0 h0) (@nil Z)) i ltac:(lia)) as Hstep.
  rewrite Hread in Hstep.
  assert (Hs : side = 1) by lia.
  rewrite Hs in Hstep, PreH36. simpl in Hstep.
  assert (Hb : Z.leb (Znth i (Znth x b0 inhabitant) 0) middle = false) by (apply Z.leb_gt; lia).
  rewrite Hb in Hstep.
  rewrite Hstep. rewrite Z.add_0_r. lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_6_3 : separate_pair_entail_wit_6_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_separate_pair_entail_wit_6_3_split_goal_1.
  - Goal_apply proof_of_separate_pair_entail_wit_6_3_split_goal_2.
Qed.

Lemma proof_of_separate_pair_entail_wit_6_4_split_goal_1 : separate_pair_entail_wit_6_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH27 in PreH37.
  eapply ball_mark_skip__mark_x; [lia|exact PreH37].
Qed.

Lemma proof_of_separate_pair_entail_wit_6_4_split_goal_2 : separate_pair_entail_wit_6_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_stack_access__mark_x b0 h0 x m i inhabitant
    PreH20 ltac:(lia) PreH21 ltac:(lia) ltac:(lia)) as [Hlen Hread].
  pose proof (ball_prefix_chosen__mark_x middle side
    (Znth x (BallStacks b0 h0) (@nil Z)) i ltac:(lia)) as Hstep.
  rewrite Hread in Hstep.
  assert (Hs : side = 0) by lia.
  rewrite Hs in Hstep, PreH36. simpl in Hstep.
  assert (Hb : Z.leb (Znth i (Znth x b0 inhabitant) 0) middle = true) by (apply Z.leb_le; lia).
  rewrite Hb in Hstep.
  rewrite Hstep. rewrite Z.add_0_r. lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_6_4 : separate_pair_entail_wit_6_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_separate_pair_entail_wit_6_4_split_goal_1.
  - Goal_apply proof_of_separate_pair_entail_wit_6_4_split_goal_2.
Qed.

Lemma proof_of_separate_pair_entail_wit_7_1_split_goal_1 : separate_pair_entail_wit_7_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: apply ball_mark_zero__mark_y_entry.
Qed.

Lemma proof_of_separate_pair_entail_wit_7_1_split_goal_2 : separate_pair_entail_wit_7_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: subst side.
  all: eapply ball_mark_complete_early__mark_y_entry with (i := i); [lia | lia | eassumption].
Qed.

Lemma proof_of_separate_pair_entail_wit_7_1_split_goal_3 : separate_pair_entail_wit_7_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite ball_zero_sum__mark_y_entry.
  all: change (0 = Z.min (m - selected) 0).
  all: rewrite Z.min_r by lia; reflexivity.
Qed.

Lemma proof_of_separate_pair_entail_wit_7_1_split_goal_4 : separate_pair_entail_wit_7_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite ball_zero_sum__mark_y_entry; lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_7_1_split_goal_5 : separate_pair_entail_wit_7_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: subst side.
  all: assert (Hlen : Zlength (Znth x (BallStacks b0 h0) (@nil Z)) = m)
    by (eapply ball_stack_length__mark_y_entry; [eassumption | lia | lia | eassumption]).
  all: replace selected with selected by lia.
  all: eapply (ball_cap_complete__mark_y_entry middle 1 i m
    (Znth x (BallStacks b0 h0) (@nil Z)) selected);
    [exact Hlen | lia | eassumption | lia].
Qed.

Lemma proof_of_separate_pair_entail_wit_7_1 : separate_pair_entail_wit_7_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_separate_pair_entail_wit_7_1_split_goal_1.
  - Goal_apply proof_of_separate_pair_entail_wit_7_1_split_goal_2.
  - Goal_apply proof_of_separate_pair_entail_wit_7_1_split_goal_3.
  - Goal_apply proof_of_separate_pair_entail_wit_7_1_split_goal_4.
  - Goal_apply proof_of_separate_pair_entail_wit_7_1_split_goal_5.
Qed.

Lemma proof_of_separate_pair_entail_wit_7_2_split_goal_1 : separate_pair_entail_wit_7_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: apply ball_mark_zero__mark_y_entry.
Qed.

Lemma proof_of_separate_pair_entail_wit_7_2_split_goal_2 : separate_pair_entail_wit_7_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: subst side.
  all: eapply ball_mark_complete_early__mark_y_entry with (i := i); [lia | lia | eassumption].
Qed.

Lemma proof_of_separate_pair_entail_wit_7_2_split_goal_3 : separate_pair_entail_wit_7_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite ball_zero_sum__mark_y_entry.
  all: change (0 = Z.min (m - selected) 0).
  all: rewrite Z.min_r by lia; reflexivity.
Qed.

Lemma proof_of_separate_pair_entail_wit_7_2_split_goal_4 : separate_pair_entail_wit_7_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite ball_zero_sum__mark_y_entry; lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_7_2_split_goal_5 : separate_pair_entail_wit_7_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: subst side.
  all: assert (Hlen : Zlength (Znth x (BallStacks b0 h0) (@nil Z)) = m)
    by (eapply ball_stack_length__mark_y_entry; [eassumption | lia | lia | eassumption]).
  all: replace selected with selected by lia.
  all: eapply (ball_cap_complete__mark_y_entry middle 0 i m
    (Znth x (BallStacks b0 h0) (@nil Z)) selected);
    [exact Hlen | lia | eassumption | lia].
Qed.

Lemma proof_of_separate_pair_entail_wit_7_2 : separate_pair_entail_wit_7_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_separate_pair_entail_wit_7_2_split_goal_1.
  - Goal_apply proof_of_separate_pair_entail_wit_7_2_split_goal_2.
  - Goal_apply proof_of_separate_pair_entail_wit_7_2_split_goal_3.
  - Goal_apply proof_of_separate_pair_entail_wit_7_2_split_goal_4.
  - Goal_apply proof_of_separate_pair_entail_wit_7_2_split_goal_5.
Qed.

Lemma proof_of_separate_pair_entail_wit_7_3_split_goal_1 : separate_pair_entail_wit_7_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: apply ball_mark_zero__mark_y_entry.
Qed.

Lemma proof_of_separate_pair_entail_wit_7_3_split_goal_2 : separate_pair_entail_wit_7_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: subst side.
  all: eapply ball_mark_complete_early__mark_y_entry with (i := i); [lia | lia | eassumption].
Qed.

Lemma proof_of_separate_pair_entail_wit_7_3_split_goal_3 : separate_pair_entail_wit_7_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite ball_zero_sum__mark_y_entry.
  all: change (0 = Z.min (m - selected) 0).
  all: rewrite Z.min_r by lia; reflexivity.
Qed.

Lemma proof_of_separate_pair_entail_wit_7_3_split_goal_4 : separate_pair_entail_wit_7_3_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite ball_zero_sum__mark_y_entry; lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_7_3_split_goal_5 : separate_pair_entail_wit_7_3_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: subst side.
  all: assert (Hlen : Zlength (Znth x (BallStacks b0 h0) (@nil Z)) = m)
    by (eapply ball_stack_length__mark_y_entry; [eassumption | lia | lia | eassumption]).
  all: replace selected with selected by lia.
  all: eapply (ball_cap_complete__mark_y_entry middle 0 i m
    (Znth x (BallStacks b0 h0) (@nil Z)) selected);
    [exact Hlen | lia | eassumption | lia].
Qed.

Lemma proof_of_separate_pair_entail_wit_7_3 : separate_pair_entail_wit_7_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_separate_pair_entail_wit_7_3_split_goal_1.
  - Goal_apply proof_of_separate_pair_entail_wit_7_3_split_goal_2.
  - Goal_apply proof_of_separate_pair_entail_wit_7_3_split_goal_3.
  - Goal_apply proof_of_separate_pair_entail_wit_7_3_split_goal_4.
  - Goal_apply proof_of_separate_pair_entail_wit_7_3_split_goal_5.
Qed.

Lemma proof_of_separate_pair_entail_wit_7_4_split_goal_1 : separate_pair_entail_wit_7_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: apply ball_mark_zero__mark_y_entry.
Qed.

Lemma proof_of_separate_pair_entail_wit_7_4_split_goal_2 : separate_pair_entail_wit_7_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: subst side.
  all: eapply ball_mark_complete_early__mark_y_entry with (i := i); [lia | lia | eassumption].
Qed.

Lemma proof_of_separate_pair_entail_wit_7_4_split_goal_3 : separate_pair_entail_wit_7_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite ball_zero_sum__mark_y_entry.
  all: change (0 = Z.min (m - selected) 0).
  all: rewrite Z.min_r by lia; reflexivity.
Qed.

Lemma proof_of_separate_pair_entail_wit_7_4_split_goal_4 : separate_pair_entail_wit_7_4_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite ball_zero_sum__mark_y_entry; lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_7_4_split_goal_5 : separate_pair_entail_wit_7_4_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: subst side.
  all: assert (Hlen : Zlength (Znth x (BallStacks b0 h0) (@nil Z)) = m)
    by (eapply ball_stack_length__mark_y_entry; [eassumption | lia | lia | eassumption]).
  all: replace selected with selected by lia.
  all: eapply (ball_cap_complete__mark_y_entry middle 1 i m
    (Znth x (BallStacks b0 h0) (@nil Z)) selected);
    [exact Hlen | lia | eassumption | lia].
Qed.

Lemma proof_of_separate_pair_entail_wit_7_4 : separate_pair_entail_wit_7_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_separate_pair_entail_wit_7_4_split_goal_1.
  - Goal_apply proof_of_separate_pair_entail_wit_7_4_split_goal_2.
  - Goal_apply proof_of_separate_pair_entail_wit_7_4_split_goal_3.
  - Goal_apply proof_of_separate_pair_entail_wit_7_4_split_goal_4.
  - Goal_apply proof_of_separate_pair_entail_wit_7_4_split_goal_5.
Qed.

Lemma proof_of_separate_pair_entail_wit_8_1_split_goal_1 : separate_pair_entail_wit_8_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hs : side = 0) by lia. subst side.
  destruct (ball_stack_value__mark_y b0 h0 y m i inhabitant
    PreH20 ltac:(lia) PreH22 ltac:(lia) PreH6) as [Hlen Hvalue].
  apply (proj1 (ball_mark_prefix_step__mark_y middle 0 i
    (Znth y (BallStacks b0 h0) (@nil Z)) my ltac:(lia) PreH40
    ltac:(right; split; [reflexivity|rewrite Hvalue; lia]))).
Qed.

Lemma proof_of_separate_pair_entail_wit_8_1_split_goal_2 : separate_pair_entail_wit_8_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hs : side = 0) by lia. subst side.
  destruct (ball_stack_value__mark_y b0 h0 y m i inhabitant
    PreH20 ltac:(lia) PreH22 ltac:(lia) PreH6) as [Hlen Hvalue].
  assert (Hchosen : (0 = 1 /\ Znth i (Znth y (BallStacks b0 h0) (@nil Z)) 0 <= middle) \/
    (0 = 0 /\ middle < Znth i (Znth y (BallStacks b0 h0) (@nil Z)) 0))
    by (right; split; [reflexivity|rewrite Hvalue; lia]).
  destruct (ball_mark_prefix_step__mark_y middle 0 i
    (Znth y (BallStacks b0 h0) (@nil Z)) my ltac:(lia) PreH40 Hchosen) as [Hmark Hsum].
  rewrite Hsum, (ball_count_selected__mark_y middle 0 i
    (Znth y (BallStacks b0 h0) (@nil Z)) ltac:(lia) Hchosen).
  apply ball_min_increment__mark_y; [exact PreH38|lia].
Qed.

Lemma proof_of_separate_pair_entail_wit_8_1_split_goal_3 : separate_pair_entail_wit_8_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH40 as [Hlen [Hbits [Hzero Hside]]].
  rewrite ball_replace_sum__mark_y by lia.
  rewrite (Hzero i ltac:(lia)). lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_8_1 : separate_pair_entail_wit_8_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_separate_pair_entail_wit_8_1_split_goal_1.
  - Goal_apply proof_of_separate_pair_entail_wit_8_1_split_goal_2.
  - Goal_apply proof_of_separate_pair_entail_wit_8_1_split_goal_3.
Qed.

Lemma proof_of_separate_pair_entail_wit_8_2_split_goal_1 : separate_pair_entail_wit_8_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hs : side = 1) by lia. subst side.
  destruct (ball_stack_value__mark_y b0 h0 y m i inhabitant
    PreH20 ltac:(lia) PreH22 ltac:(lia) PreH6) as [Hlen Hvalue].
  apply (proj1 (ball_mark_prefix_step__mark_y middle 1 i
    (Znth y (BallStacks b0 h0) (@nil Z)) my ltac:(lia) PreH40
    ltac:(left; split; [reflexivity|rewrite Hvalue; lia]))).
Qed.

Lemma proof_of_separate_pair_entail_wit_8_2_split_goal_2 : separate_pair_entail_wit_8_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hs : side = 1) by lia. subst side.
  destruct (ball_stack_value__mark_y b0 h0 y m i inhabitant
    PreH20 ltac:(lia) PreH22 ltac:(lia) PreH6) as [Hlen Hvalue].
  assert (Hchosen : (1 = 1 /\ Znth i (Znth y (BallStacks b0 h0) (@nil Z)) 0 <= middle) \/
    (1 = 0 /\ middle < Znth i (Znth y (BallStacks b0 h0) (@nil Z)) 0))
    by (left; split; [reflexivity|rewrite Hvalue; lia]).
  destruct (ball_mark_prefix_step__mark_y middle 1 i
    (Znth y (BallStacks b0 h0) (@nil Z)) my ltac:(lia) PreH40 Hchosen) as [Hmark Hsum].
  rewrite Hsum, (ball_count_selected__mark_y middle 1 i
    (Znth y (BallStacks b0 h0) (@nil Z)) ltac:(lia) Hchosen).
  apply ball_min_increment__mark_y; [exact PreH38|lia].
Qed.

Lemma proof_of_separate_pair_entail_wit_8_2_split_goal_3 : separate_pair_entail_wit_8_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH40 as [Hlen [Hbits [Hzero Hside]]].
  rewrite ball_replace_sum__mark_y by lia.
  rewrite (Hzero i ltac:(lia)). lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_8_2 : separate_pair_entail_wit_8_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_separate_pair_entail_wit_8_2_split_goal_1.
  - Goal_apply proof_of_separate_pair_entail_wit_8_2_split_goal_2.
  - Goal_apply proof_of_separate_pair_entail_wit_8_2_split_goal_3.
Qed.

Lemma proof_of_separate_pair_entail_wit_8_3_split_goal_1 : separate_pair_entail_wit_8_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hs : side = 0) by lia. subst side.
  apply ball_mark_skip__mark_y; [lia|exact PreH40].
Qed.

Lemma proof_of_separate_pair_entail_wit_8_3_split_goal_2 : separate_pair_entail_wit_8_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hs : side = 0) by lia. subst side.
  destruct (ball_stack_value__mark_y b0 h0 y m i inhabitant
    PreH20 ltac:(lia) PreH22 ltac:(lia) PreH6) as [Hlen Hvalue].
  rewrite ball_count_skipped__mark_y; [exact PreH38|lia|].
  left. split; [reflexivity|]. rewrite Hvalue. lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_8_3 : separate_pair_entail_wit_8_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_separate_pair_entail_wit_8_3_split_goal_1.
  - Goal_apply proof_of_separate_pair_entail_wit_8_3_split_goal_2.
Qed.

Lemma proof_of_separate_pair_entail_wit_8_4_split_goal_1 : separate_pair_entail_wit_8_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hs : side = 1) by lia. subst side.
  apply ball_mark_skip__mark_y; [lia|exact PreH40].
Qed.

Lemma proof_of_separate_pair_entail_wit_8_4_split_goal_2 : separate_pair_entail_wit_8_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hs : side = 1) by lia. subst side.
  destruct (ball_stack_value__mark_y b0 h0 y m i inhabitant
    PreH20 ltac:(lia) PreH22 ltac:(lia) PreH6) as [Hlen Hvalue].
  rewrite ball_count_skipped__mark_y; [exact PreH38|lia|].
  right. split; [reflexivity|]. rewrite Hvalue. lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_8_4 : separate_pair_entail_wit_8_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_separate_pair_entail_wit_8_4_split_goal_1.
  - Goal_apply proof_of_separate_pair_entail_wit_8_4_split_goal_2.
Qed.

Lemma proof_of_separate_pair_entail_wit_9_1_split_goal_1 : separate_pair_entail_wit_9_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: lazymatch goal with
  | Hstore : BallStorage ?bs ?hs, Hempty : @eq Z (@Znth _ ?ep ?hs _) Z0 |-
      @eq _ (@Znth _ ?ep (BallStacks ?bs ?hs) _) _ =>
      rewrite (ball_stack_cell__selection_exit bs hs ep Hstore ltac:(lia)), Hempty
  end.
  all: rewrite !Zsublist_nil by lia.
  all: reflexivity.
Qed.

Lemma proof_of_separate_pair_entail_wit_9_1_split_goal_2 : separate_pair_entail_wit_9_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: symmetry; apply sublist_self; symmetry.
  all: eapply ball_stack_length__selection_exit; eauto; lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_9_1_split_goal_3 : separate_pair_entail_wit_9_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold BallFrame; intros; reflexivity.
Qed.

Lemma proof_of_separate_pair_entail_wit_9_1_split_goal_4 : separate_pair_entail_wit_9_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold BallLogIn; rewrite Zsublist_nil by lia; constructor.
Qed.

Lemma proof_of_separate_pair_entail_wit_9_1_split_goal_5 : separate_pair_entail_wit_9_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Zsublist_nil by lia; apply ball_run_empty__selection_exit.
Qed.

Lemma proof_of_separate_pair_entail_wit_9_1_split_goal_6 : separate_pair_entail_wit_9_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold BallFrame; intros; reflexivity.
Qed.

Lemma proof_of_separate_pair_entail_wit_9_1_split_goal_7 : separate_pair_entail_wit_9_1_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: lazymatch goal with
  | Hstore : BallStorage ?bs ?hs,
    Hheight : @eq Z (@Znth _ ?xp ?hs _) ?m,
    Hleft : @eq Z ?lc (Z.add (BallSideCount ?mid (@Znth _ ?xp (BallStacks ?bs ?hs) _))
      (BallSideCount ?mid (@Znth _ ?yp (BallStacks ?bs ?hs) _))) |- _ =>
      pose proof (ball_side_bound__selection_exit mid (Znth xp (BallStacks bs hs) (@nil Z)));
      pose proof (ball_side_bound__selection_exit mid (Znth yp (BallStacks bs hs) (@nil Z)));
      assert (Hxl : Zlength (Znth xp (BallStacks bs hs) (@nil Z)) = m) by (eapply ball_stack_length__selection_exit; eauto; lia);
      assert (Hyl : Zlength (Znth yp (BallStacks bs hs) (@nil Z)) = m) by (eapply ball_stack_length__selection_exit; eauto; lia)
  end.
  all: lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_9_1_split_goal_8 : separate_pair_entail_wit_9_1_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: lazymatch goal with
  | Hmx : BallMarked ?mid ?side ?m ?xs ?mx,
    Hmy : BallMarked ?mid ?side ?upto ?ys ?my,
    Hsumx : @eq Z ?kx (sum ?mx),
    Hsumselected : @eq Z ?selected (Z.add ?kx (sum ?my)) |- _ =>
      assert (Hxl : Zlength xs = m) by (eapply ball_stack_length__selection_exit; eauto; lia);
      assert (Hyl : Zlength ys = m) by (eapply ball_stack_length__selection_exit; eauto; lia);
      assert (Hcomplete : selected = m /\ BallSelection mid side m xs ys mx my kx)
        by (eapply ball_selection_complete__selection_exit with (i := upto); eauto; lia)
  end.
  all: subst; tauto.
Qed.

Lemma proof_of_separate_pair_entail_wit_9_1_split_goal_9 : separate_pair_entail_wit_9_1_split_goal_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: lazymatch goal with
  | Hmx : BallMarked ?mid ?side ?m ?xs ?mx,
    Hmy : BallMarked ?mid ?side ?upto ?ys ?my,
    Hsumx : @eq Z ?kx (sum ?mx),
    Hsumselected : @eq Z ?selected (Z.add ?kx (sum ?my)) |- _ =>
      assert (Hxl : Zlength xs = m) by (eapply ball_stack_length__selection_exit; eauto; lia);
      assert (Hyl : Zlength ys = m) by (eapply ball_stack_length__selection_exit; eauto; lia);
      assert (Hcomplete : selected = m /\ BallSelection mid side m xs ys mx my kx)
        by (eapply ball_selection_complete__selection_exit with (i := upto); eauto; lia)
  end.
  all: subst; tauto.
Qed.

Lemma proof_of_separate_pair_entail_wit_9_1 : separate_pair_entail_wit_9_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_separate_pair_entail_wit_9_1_split_goal_1.
  - Goal_apply proof_of_separate_pair_entail_wit_9_1_split_goal_2.
  - Goal_apply proof_of_separate_pair_entail_wit_9_1_split_goal_3.
  - Goal_apply proof_of_separate_pair_entail_wit_9_1_split_goal_4.
  - Goal_apply proof_of_separate_pair_entail_wit_9_1_split_goal_5.
  - Goal_apply proof_of_separate_pair_entail_wit_9_1_split_goal_6.
  - Goal_apply proof_of_separate_pair_entail_wit_9_1_split_goal_7.
  - Goal_apply proof_of_separate_pair_entail_wit_9_1_split_goal_8.
  - Goal_apply proof_of_separate_pair_entail_wit_9_1_split_goal_9.
Qed.

Lemma proof_of_separate_pair_entail_wit_9_2_split_goal_1 : separate_pair_entail_wit_9_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: lazymatch goal with
  | Hstore : BallStorage ?bs ?hs, Hempty : @eq Z (@Znth _ ?ep ?hs _) Z0 |-
      @eq _ (@Znth _ ?ep (BallStacks ?bs ?hs) _) _ =>
      rewrite (ball_stack_cell__selection_exit bs hs ep Hstore ltac:(lia)), Hempty
  end.
  all: rewrite !Zsublist_nil by lia.
  all: reflexivity.
Qed.

Lemma proof_of_separate_pair_entail_wit_9_2_split_goal_2 : separate_pair_entail_wit_9_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: symmetry; apply sublist_self; symmetry.
  all: eapply ball_stack_length__selection_exit; eauto; lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_9_2_split_goal_3 : separate_pair_entail_wit_9_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold BallFrame; intros; reflexivity.
Qed.

Lemma proof_of_separate_pair_entail_wit_9_2_split_goal_4 : separate_pair_entail_wit_9_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold BallLogIn; rewrite Zsublist_nil by lia; constructor.
Qed.

Lemma proof_of_separate_pair_entail_wit_9_2_split_goal_5 : separate_pair_entail_wit_9_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Zsublist_nil by lia; apply ball_run_empty__selection_exit.
Qed.

Lemma proof_of_separate_pair_entail_wit_9_2_split_goal_6 : separate_pair_entail_wit_9_2_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold BallFrame; intros; reflexivity.
Qed.

Lemma proof_of_separate_pair_entail_wit_9_2_split_goal_7 : separate_pair_entail_wit_9_2_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: lazymatch goal with
  | Hstore : BallStorage ?bs ?hs,
    Hheight : @eq Z (@Znth _ ?xp ?hs _) ?m,
    Hleft : @eq Z ?lc (Z.add (BallSideCount ?mid (@Znth _ ?xp (BallStacks ?bs ?hs) _))
      (BallSideCount ?mid (@Znth _ ?yp (BallStacks ?bs ?hs) _))) |- _ =>
      pose proof (ball_side_bound__selection_exit mid (Znth xp (BallStacks bs hs) (@nil Z)));
      pose proof (ball_side_bound__selection_exit mid (Znth yp (BallStacks bs hs) (@nil Z)));
      assert (Hxl : Zlength (Znth xp (BallStacks bs hs) (@nil Z)) = m) by (eapply ball_stack_length__selection_exit; eauto; lia);
      assert (Hyl : Zlength (Znth yp (BallStacks bs hs) (@nil Z)) = m) by (eapply ball_stack_length__selection_exit; eauto; lia)
  end.
  all: lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_9_2_split_goal_8 : separate_pair_entail_wit_9_2_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: lazymatch goal with
  | Hmx : BallMarked ?mid ?side ?m ?xs ?mx,
    Hmy : BallMarked ?mid ?side ?upto ?ys ?my,
    Hsumx : @eq Z ?kx (sum ?mx),
    Hsumselected : @eq Z ?selected (Z.add ?kx (sum ?my)) |- _ =>
      assert (Hxl : Zlength xs = m) by (eapply ball_stack_length__selection_exit; eauto; lia);
      assert (Hyl : Zlength ys = m) by (eapply ball_stack_length__selection_exit; eauto; lia);
      assert (Hcomplete : selected = m /\ BallSelection mid side m xs ys mx my kx)
        by (eapply ball_selection_complete__selection_exit with (i := upto); eauto; lia)
  end.
  all: subst; tauto.
Qed.

Lemma proof_of_separate_pair_entail_wit_9_2_split_goal_9 : separate_pair_entail_wit_9_2_split_goal_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: lazymatch goal with
  | Hmx : BallMarked ?mid ?side ?m ?xs ?mx,
    Hmy : BallMarked ?mid ?side ?upto ?ys ?my,
    Hsumx : @eq Z ?kx (sum ?mx),
    Hsumselected : @eq Z ?selected (Z.add ?kx (sum ?my)) |- _ =>
      assert (Hxl : Zlength xs = m) by (eapply ball_stack_length__selection_exit; eauto; lia);
      assert (Hyl : Zlength ys = m) by (eapply ball_stack_length__selection_exit; eauto; lia);
      assert (Hcomplete : selected = m /\ BallSelection mid side m xs ys mx my kx)
        by (eapply ball_selection_complete__selection_exit with (i := upto); eauto; lia)
  end.
  all: subst; tauto.
Qed.

Lemma proof_of_separate_pair_entail_wit_9_2 : separate_pair_entail_wit_9_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_separate_pair_entail_wit_9_2_split_goal_1.
  - Goal_apply proof_of_separate_pair_entail_wit_9_2_split_goal_2.
  - Goal_apply proof_of_separate_pair_entail_wit_9_2_split_goal_3.
  - Goal_apply proof_of_separate_pair_entail_wit_9_2_split_goal_4.
  - Goal_apply proof_of_separate_pair_entail_wit_9_2_split_goal_5.
  - Goal_apply proof_of_separate_pair_entail_wit_9_2_split_goal_6.
  - Goal_apply proof_of_separate_pair_entail_wit_9_2_split_goal_7.
  - Goal_apply proof_of_separate_pair_entail_wit_9_2_split_goal_8.
  - Goal_apply proof_of_separate_pair_entail_wit_9_2_split_goal_9.
Qed.

Lemma proof_of_separate_pair_entail_wit_9_3_split_goal_1 : separate_pair_entail_wit_9_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: lazymatch goal with
  | Hstore : BallStorage ?bs ?hs, Hempty : @eq Z (@Znth _ ?ep ?hs _) Z0 |-
      @eq _ (@Znth _ ?ep (BallStacks ?bs ?hs) _) _ =>
      rewrite (ball_stack_cell__selection_exit bs hs ep Hstore ltac:(lia)), Hempty
  end.
  all: rewrite !Zsublist_nil by lia.
  all: reflexivity.
Qed.

Lemma proof_of_separate_pair_entail_wit_9_3_split_goal_2 : separate_pair_entail_wit_9_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: symmetry; apply sublist_self; symmetry.
  all: eapply ball_stack_length__selection_exit; eauto; lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_9_3_split_goal_3 : separate_pair_entail_wit_9_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold BallFrame; intros; reflexivity.
Qed.

Lemma proof_of_separate_pair_entail_wit_9_3_split_goal_4 : separate_pair_entail_wit_9_3_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold BallLogIn; rewrite Zsublist_nil by lia; constructor.
Qed.

Lemma proof_of_separate_pair_entail_wit_9_3_split_goal_5 : separate_pair_entail_wit_9_3_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Zsublist_nil by lia; apply ball_run_empty__selection_exit.
Qed.

Lemma proof_of_separate_pair_entail_wit_9_3_split_goal_6 : separate_pair_entail_wit_9_3_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold BallFrame; intros; reflexivity.
Qed.

Lemma proof_of_separate_pair_entail_wit_9_3_split_goal_7 : separate_pair_entail_wit_9_3_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: lazymatch goal with
  | Hstore : BallStorage ?bs ?hs,
    Hheight : @eq Z (@Znth _ ?xp ?hs _) ?m,
    Hleft : @eq Z ?lc (Z.add (BallSideCount ?mid (@Znth _ ?xp (BallStacks ?bs ?hs) _))
      (BallSideCount ?mid (@Znth _ ?yp (BallStacks ?bs ?hs) _))) |- _ =>
      pose proof (ball_side_bound__selection_exit mid (Znth xp (BallStacks bs hs) (@nil Z)));
      pose proof (ball_side_bound__selection_exit mid (Znth yp (BallStacks bs hs) (@nil Z)));
      assert (Hxl : Zlength (Znth xp (BallStacks bs hs) (@nil Z)) = m) by (eapply ball_stack_length__selection_exit; eauto; lia);
      assert (Hyl : Zlength (Znth yp (BallStacks bs hs) (@nil Z)) = m) by (eapply ball_stack_length__selection_exit; eauto; lia)
  end.
  all: lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_9_3_split_goal_8 : separate_pair_entail_wit_9_3_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: lazymatch goal with
  | Hmx : BallMarked ?mid ?side ?m ?xs ?mx,
    Hmy : BallMarked ?mid ?side ?upto ?ys ?my,
    Hsumx : @eq Z ?kx (sum ?mx),
    Hsumselected : @eq Z ?selected (Z.add ?kx (sum ?my)) |- _ =>
      assert (Hxl : Zlength xs = m) by (eapply ball_stack_length__selection_exit; eauto; lia);
      assert (Hyl : Zlength ys = m) by (eapply ball_stack_length__selection_exit; eauto; lia);
      assert (Hcomplete : selected = m /\ BallSelection mid side m xs ys mx my kx)
        by (eapply ball_selection_complete__selection_exit with (i := upto); eauto; lia)
  end.
  all: subst; tauto.
Qed.

Lemma proof_of_separate_pair_entail_wit_9_3 : separate_pair_entail_wit_9_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_separate_pair_entail_wit_9_3_split_goal_1.
  - Goal_apply proof_of_separate_pair_entail_wit_9_3_split_goal_2.
  - Goal_apply proof_of_separate_pair_entail_wit_9_3_split_goal_3.
  - Goal_apply proof_of_separate_pair_entail_wit_9_3_split_goal_4.
  - Goal_apply proof_of_separate_pair_entail_wit_9_3_split_goal_5.
  - Goal_apply proof_of_separate_pair_entail_wit_9_3_split_goal_6.
  - Goal_apply proof_of_separate_pair_entail_wit_9_3_split_goal_7.
  - Goal_apply proof_of_separate_pair_entail_wit_9_3_split_goal_8.
Qed.

Lemma proof_of_separate_pair_entail_wit_9_4_split_goal_1 : separate_pair_entail_wit_9_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: lazymatch goal with
  | Hstore : BallStorage ?bs ?hs, Hempty : @eq Z (@Znth _ ?ep ?hs _) Z0 |-
      @eq _ (@Znth _ ?ep (BallStacks ?bs ?hs) _) _ =>
      rewrite (ball_stack_cell__selection_exit bs hs ep Hstore ltac:(lia)), Hempty
  end.
  all: rewrite !Zsublist_nil by lia.
  all: reflexivity.
Qed.

Lemma proof_of_separate_pair_entail_wit_9_4_split_goal_2 : separate_pair_entail_wit_9_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: symmetry; apply sublist_self; symmetry.
  all: eapply ball_stack_length__selection_exit; eauto; lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_9_4_split_goal_3 : separate_pair_entail_wit_9_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold BallFrame; intros; reflexivity.
Qed.

Lemma proof_of_separate_pair_entail_wit_9_4_split_goal_4 : separate_pair_entail_wit_9_4_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold BallLogIn; rewrite Zsublist_nil by lia; constructor.
Qed.

Lemma proof_of_separate_pair_entail_wit_9_4_split_goal_5 : separate_pair_entail_wit_9_4_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Zsublist_nil by lia; apply ball_run_empty__selection_exit.
Qed.

Lemma proof_of_separate_pair_entail_wit_9_4_split_goal_6 : separate_pair_entail_wit_9_4_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold BallFrame; intros; reflexivity.
Qed.

Lemma proof_of_separate_pair_entail_wit_9_4_split_goal_7 : separate_pair_entail_wit_9_4_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: lazymatch goal with
  | Hstore : BallStorage ?bs ?hs,
    Hheight : @eq Z (@Znth _ ?xp ?hs _) ?m,
    Hleft : @eq Z ?lc (Z.add (BallSideCount ?mid (@Znth _ ?xp (BallStacks ?bs ?hs) _))
      (BallSideCount ?mid (@Znth _ ?yp (BallStacks ?bs ?hs) _))) |- _ =>
      pose proof (ball_side_bound__selection_exit mid (Znth xp (BallStacks bs hs) (@nil Z)));
      pose proof (ball_side_bound__selection_exit mid (Znth yp (BallStacks bs hs) (@nil Z)));
      assert (Hxl : Zlength (Znth xp (BallStacks bs hs) (@nil Z)) = m) by (eapply ball_stack_length__selection_exit; eauto; lia);
      assert (Hyl : Zlength (Znth yp (BallStacks bs hs) (@nil Z)) = m) by (eapply ball_stack_length__selection_exit; eauto; lia)
  end.
  all: lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_9_4_split_goal_8 : separate_pair_entail_wit_9_4_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: lazymatch goal with
  | Hmx : BallMarked ?mid ?side ?m ?xs ?mx,
    Hmy : BallMarked ?mid ?side ?upto ?ys ?my,
    Hsumx : @eq Z ?kx (sum ?mx),
    Hsumselected : @eq Z ?selected (Z.add ?kx (sum ?my)) |- _ =>
      assert (Hxl : Zlength xs = m) by (eapply ball_stack_length__selection_exit; eauto; lia);
      assert (Hyl : Zlength ys = m) by (eapply ball_stack_length__selection_exit; eauto; lia);
      assert (Hcomplete : selected = m /\ BallSelection mid side m xs ys mx my kx)
        by (eapply ball_selection_complete__selection_exit with (i := upto); eauto; lia)
  end.
  all: subst; tauto.
Qed.

Lemma proof_of_separate_pair_entail_wit_9_4 : separate_pair_entail_wit_9_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_separate_pair_entail_wit_9_4_split_goal_1.
  - Goal_apply proof_of_separate_pair_entail_wit_9_4_split_goal_2.
  - Goal_apply proof_of_separate_pair_entail_wit_9_4_split_goal_3.
  - Goal_apply proof_of_separate_pair_entail_wit_9_4_split_goal_4.
  - Goal_apply proof_of_separate_pair_entail_wit_9_4_split_goal_5.
  - Goal_apply proof_of_separate_pair_entail_wit_9_4_split_goal_6.
  - Goal_apply proof_of_separate_pair_entail_wit_9_4_split_goal_7.
  - Goal_apply proof_of_separate_pair_entail_wit_9_4_split_goal_8.
Qed.

Lemma proof_of_separate_pair_entail_wit_10_split_goal_1 : separate_pair_entail_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Znth e (BallStacks b1 h1) (@nil Z) = rev (sublist (m-(i+1)) m (Znth y (BallStacks b0 h0) (@nil Z))) /\
    Znth y (BallStacks b1 h1) (@nil Z) = sublist 0 (m-(i+1)) (Znth y (BallStacks b0 h0) (@nil Z)) /\
    Znth x (BallStacks b1 h1) (@nil Z) = Znth x (BallStacks b h) (@nil Z)) as Htransfer.
  { eapply (ball_transfer_step__pair_shift_y m i x y e
      (BallStacks b h) (BallStacks b1 h1) (Znth y (BallStacks b0 h0) (@nil Z)));
      try eassumption; try lia.
    - apply ball_stacks_length__pair_shift_y. assumption.
    - match goal with H : BallSelection ?mid ?side ?m ?xs ?ys ?mx ?my ?k |- _ =>
        pose proof (ball_selection_lengths__pair_shift_y mid side m xs ys mx my k H) as Hlengths
      end. tauto. }
  intuition congruence.
Qed.

Lemma proof_of_separate_pair_entail_wit_10_split_goal_2 : separate_pair_entail_wit_10_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Znth e (BallStacks b1 h1) (@nil Z) = rev (sublist (m-(i+1)) m (Znth y (BallStacks b0 h0) (@nil Z))) /\
    Znth y (BallStacks b1 h1) (@nil Z) = sublist 0 (m-(i+1)) (Znth y (BallStacks b0 h0) (@nil Z)) /\
    Znth x (BallStacks b1 h1) (@nil Z) = Znth x (BallStacks b h) (@nil Z)) as Htransfer.
  { eapply (ball_transfer_step__pair_shift_y m i x y e
      (BallStacks b h) (BallStacks b1 h1) (Znth y (BallStacks b0 h0) (@nil Z)));
      try eassumption; try lia.
    - apply ball_stacks_length__pair_shift_y. assumption.
    - match goal with H : BallSelection ?mid ?side ?m ?xs ?ys ?mx ?my ?k |- _ =>
        pose proof (ball_selection_lengths__pair_shift_y mid side m xs ys mx my k H) as Hlengths
      end. tauto. }
  intuition congruence.
Qed.

Lemma proof_of_separate_pair_entail_wit_10_split_goal_3 : separate_pair_entail_wit_10_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Znth e (BallStacks b1 h1) (@nil Z) = rev (sublist (m-(i+1)) m (Znth y (BallStacks b0 h0) (@nil Z))) /\
    Znth y (BallStacks b1 h1) (@nil Z) = sublist 0 (m-(i+1)) (Znth y (BallStacks b0 h0) (@nil Z)) /\
    Znth x (BallStacks b1 h1) (@nil Z) = Znth x (BallStacks b h) (@nil Z)) as Htransfer.
  { eapply (ball_transfer_step__pair_shift_y m i x y e
      (BallStacks b h) (BallStacks b1 h1) (Znth y (BallStacks b0 h0) (@nil Z)));
      try eassumption; try lia.
    - apply ball_stacks_length__pair_shift_y. assumption.
    - match goal with H : BallSelection ?mid ?side ?m ?xs ?ys ?mx ?my ?k |- _ =>
        pose proof (ball_selection_lengths__pair_shift_y mid side m xs ys mx my k H) as Hlengths
      end. tauto. }
  intuition congruence.
Qed.

Lemma proof_of_separate_pair_entail_wit_10_split_goal_4 : separate_pair_entail_wit_10_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  transitivity (sublist 0 k0 log).
  - eapply (ball_prefix_restrict__pair_shift_y log1 log k k0); [lia | eassumption].
  - assumption.
Qed.

Lemma proof_of_separate_pair_entail_wit_10_split_goal_5 : separate_pair_entail_wit_10_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia).
  eapply (ball_frame_trans__pair_shift_y (cons x (cons y (cons e (@nil Z))))
    (BallStacks b0 h0) (BallStacks b h) (BallStacks b1 h1)).
  - eassumption.
  - apply (ball_step_frame__pair_shift_y 50 m x y e (BallStacks b h) (BallStacks b1 h1)).
    + apply ball_stacks_length__pair_shift_y. assumption.
    + lia.
    + lia.
    + assumption.
Qed.

Lemma proof_of_separate_pair_entail_wit_10_split_goal_6 : separate_pair_entail_wit_10_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia).
  replace (k0+(i+1)) with (k+1) by lia.
  rewrite (ball_slice_snoc__pair_shift_y (@nil Z) log log1 k0 k); [ | lia | lia | assumption ].
  assert (Znth k log1 (@nil Z) = cons y (cons e (@nil Z))) as Hop by assumption.
  rewrite Hop.
  apply ball_login_snoc__pair_shift_y. assumption.
Qed.

Lemma proof_of_separate_pair_entail_wit_10_split_goal_7 : separate_pair_entail_wit_10_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia).
  replace (k0+(i+1)) with (k+1) by lia.
  rewrite (ball_slice_snoc__pair_shift_y (@nil Z) log log1 k0 k); [ | lia | lia | assumption ].
  assert (Znth k log1 (@nil Z) = cons y (cons e (@nil Z))) as Hop by assumption.
  rewrite Hop.
  eapply ball_run_extend__pair_shift_y; eassumption.
Qed.

Lemma proof_of_separate_pair_entail_wit_10_split_goal_8 : separate_pair_entail_wit_10_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Zlength h = 52) as Hhlen by (unfold BallStorage in *; tauto).
  assert (h1 = replace_Znth e (Znth e h 0+1) (replace_Znth y (Znth y h 0-1) h)) as Hh1 by assumption.
  rewrite Hh1.
  eapply (ball_frame_trans__pair_shift_y (cons x (cons y (cons e (@nil Z)))) h0 h).
  - assumption.
  - eapply (ball_frame_trans__pair_shift_y (cons x (cons y (cons e (@nil Z)))) h
      (replace_Znth y (Znth y h 0-1) h)).
    + apply ball_frame_replace__pair_shift_y; [exact Hhlen | lia | simpl; auto].
    + apply ball_frame_replace__pair_shift_y.
      * rewrite Zlength_replace_Znth. exact Hhlen.
      * lia.
      * simpl; auto.
Qed.

Lemma proof_of_separate_pair_entail_wit_10_split_goal_9 : separate_pair_entail_wit_10_split_goal_9.
Proof.
  LLM_pre_process ltac:(lia).
  assert (0 <= Znth y h1 0 <= m /\ 0 <= Znth e h1 0 <= m) as Hbounds.
  { eapply (ball_heights_shift__pair_shift_y m y e b h h1 (BallStacks b1 h1));
      try eassumption; lia. }
  tauto.
Qed.

Lemma proof_of_separate_pair_entail_wit_10_split_goal_10 : separate_pair_entail_wit_10_split_goal_10.
Proof.
  LLM_pre_process ltac:(lia).
  assert (0 <= Znth y h1 0 <= m /\ 0 <= Znth e h1 0 <= m) as Hbounds.
  { eapply (ball_heights_shift__pair_shift_y m y e b h h1 (BallStacks b1 h1));
      try eassumption; lia. }
  tauto.
Qed.

Lemma proof_of_separate_pair_entail_wit_10_split_goal_11 : separate_pair_entail_wit_10_split_goal_11.
Proof.
  LLM_pre_process ltac:(lia).
  assert (0 <= Znth y h1 0 <= m /\ 0 <= Znth e h1 0 <= m) as Hbounds.
  { eapply (ball_heights_shift__pair_shift_y m y e b h h1 (BallStacks b1 h1));
      try eassumption; lia. }
  tauto.
Qed.

Lemma proof_of_separate_pair_entail_wit_10_split_goal_12 : separate_pair_entail_wit_10_split_goal_12.
Proof.
  LLM_pre_process ltac:(lia).
  assert (0 <= Znth y h1 0 <= m /\ 0 <= Znth e h1 0 <= m) as Hbounds.
  { eapply (ball_heights_shift__pair_shift_y m y e b h h1 (BallStacks b1 h1));
      try eassumption; lia. }
  tauto.
Qed.

Lemma proof_of_separate_pair_entail_wit_10_split_goal_13 : separate_pair_entail_wit_10_split_goal_13.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Zlength h = 52) as Hhlen by (unfold BallStorage in *; tauto).
  assert (h1 = replace_Znth e (Znth e h 0+1) (replace_Znth y (Znth y h 0-1) h)) as Hh1 by assumption.
  rewrite Hh1.
  rewrite !Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia).
  assumption.
Qed.

Lemma proof_of_separate_pair_entail_wit_10_split_goal_14 : separate_pair_entail_wit_10_split_goal_14.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Zlength h = 52) as Hhlen by (unfold BallStorage in *; tauto).
  assert (h1 = replace_Znth e (Znth e h 0+1) (replace_Znth y (Znth y h 0-1) h)) as Hh1 by assumption.
  rewrite Hh1.
  rewrite !Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia).
  assumption.
Qed.

Lemma proof_of_separate_pair_entail_wit_10 : separate_pair_entail_wit_10.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_separate_pair_entail_wit_10_split_goal_1.
  - Goal_apply proof_of_separate_pair_entail_wit_10_split_goal_2.
  - Goal_apply proof_of_separate_pair_entail_wit_10_split_goal_3.
  - Goal_apply proof_of_separate_pair_entail_wit_10_split_goal_4.
  - Goal_apply proof_of_separate_pair_entail_wit_10_split_goal_5.
  - Goal_apply proof_of_separate_pair_entail_wit_10_split_goal_6.
  - Goal_apply proof_of_separate_pair_entail_wit_10_split_goal_7.
  - Goal_apply proof_of_separate_pair_entail_wit_10_split_goal_8.
  - Goal_apply proof_of_separate_pair_entail_wit_10_split_goal_9.
  - Goal_apply proof_of_separate_pair_entail_wit_10_split_goal_10.
  - Goal_apply proof_of_separate_pair_entail_wit_10_split_goal_11.
  - Goal_apply proof_of_separate_pair_entail_wit_10_split_goal_12.
  - Goal_apply proof_of_separate_pair_entail_wit_10_split_goal_13.
  - Goal_apply proof_of_separate_pair_entail_wit_10_split_goal_14.
Qed.

Lemma proof_of_separate_pair_entail_wit_11_split_goal_1 : separate_pair_entail_wit_11_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  replace (m-1+1) with m by lia.
  rewrite ball_marked_empty__pair_shift_y by lia.
  simpl rev. rewrite app_nil_r.
  assert (i=count_x) by lia. subst i. assumption.
Qed.

Lemma proof_of_separate_pair_entail_wit_11_split_goal_2 : separate_pair_entail_wit_11_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  replace (m-1+1) with m by lia.
  rewrite ball_marked_empty__pair_shift_y by lia.
  simpl rev. rewrite app_nil_r.
  assert (i=count_x) by lia. subst i. assumption.
Qed.

Lemma proof_of_separate_pair_entail_wit_11_split_goal_3 : separate_pair_entail_wit_11_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  match goal with H : BallSelection ?mid ?side ?m ?xs ?ys ?mx ?my ?k |- _ =>
    pose proof (ball_selection_lengths__pair_shift_y mid side m xs ys mx my k H) as Hlengths
  end.
  rewrite sublist_self by lia. assumption.
Qed.

Lemma proof_of_separate_pair_entail_wit_11_split_goal_4 : separate_pair_entail_wit_11_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  replace (k0+count_x+m-1-(m-1)) with k by lia.
  assumption.
Qed.

Lemma proof_of_separate_pair_entail_wit_11_split_goal_5 : separate_pair_entail_wit_11_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia).
  replace (k0+count_x+m-1-(m-1)) with k by lia.
  assumption.
Qed.

Lemma proof_of_separate_pair_entail_wit_11 : separate_pair_entail_wit_11.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_separate_pair_entail_wit_11_split_goal_1.
  - Goal_apply proof_of_separate_pair_entail_wit_11_split_goal_2.
  - Goal_apply proof_of_separate_pair_entail_wit_11_split_goal_3.
  - Goal_apply proof_of_separate_pair_entail_wit_11_split_goal_4.
  - Goal_apply proof_of_separate_pair_entail_wit_11_split_goal_5.
Qed.

Lemma proof_of_separate_pair_entail_wit_12_1_split_goal_1 : separate_pair_entail_wit_12_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_selection_marks__pair_route_x _ _ _ _ _ _ _ _ i PreH27 ltac:(lia) ltac:(lia)) as (Hxs & Hys & Hmx & Hmark).
  assert (Znth i mx 0 = 1) as Hbit by (destruct Hmark; lia).
  pose proof (ball_stacks_length__pair_route_x _ _ PreH33) as Hlen.
  pose proof (ball_step_stacks__pair_route_x 50 m x y e (BallStacks b h) (BallStacks b1 h1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH3) as (Hsx & Hsy & Hse).
  pose proof (ball_marked_suffix_step__pair_route_x (Znth x (BallStacks b0 h0) nil) mx i m 0 ltac:(lia) ltac:(lia) ltac:(lia)) as Hr0.
  pose proof (ball_marked_suffix_step__pair_route_x (Znth x (BallStacks b0 h0) nil) mx i m 1 ltac:(lia) ltac:(lia) ltac:(lia)) as Hr1.
  rewrite Hbit in Hr0,Hr1. simpl in Hr0,Hr1.
  replace (i-1+1) with i by lia.
  rewrite Hse,PreH55,Hr0. reflexivity.

Qed.

Lemma proof_of_separate_pair_entail_wit_12_1_split_goal_2 : separate_pair_entail_wit_12_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_selection_marks__pair_route_x _ _ _ _ _ _ _ _ i PreH27 ltac:(lia) ltac:(lia)) as (Hxs & Hys & Hmx & Hmark).
  assert (Znth i mx 0 = 1) as Hbit by (destruct Hmark; lia).
  pose proof (ball_stacks_length__pair_route_x _ _ PreH33) as Hlen.
  pose proof (ball_step_stacks__pair_route_x 50 m x y e (BallStacks b h) (BallStacks b1 h1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH3) as (Hsx & Hsy & Hse).
  pose proof (ball_marked_suffix_step__pair_route_x (Znth x (BallStacks b0 h0) nil) mx i m 0 ltac:(lia) ltac:(lia) ltac:(lia)) as Hr0.
  pose proof (ball_marked_suffix_step__pair_route_x (Znth x (BallStacks b0 h0) nil) mx i m 1 ltac:(lia) ltac:(lia) ltac:(lia)) as Hr1.
  rewrite Hbit in Hr0,Hr1. simpl in Hr0,Hr1.
  replace (i-1+1) with i by lia.  assert (Znth (Zlength (Znth x (BallStacks b h) nil)-1) (Znth x (BallStacks b h) nil) 0 = Znth i (Znth x (BallStacks b0 h0) nil) 0) as Htop.
  { rewrite PreH53. rewrite Zlength_sublist by lia.
    replace (i+1-0-1) with i by lia. rewrite Znth_sublist by lia.
    f_equal; lia. }
  rewrite Htop,PreH54 in Hsy. rewrite Hsy,Hr1. simpl.
  rewrite app_assoc. reflexivity.
Qed.

Lemma proof_of_separate_pair_entail_wit_12_1_split_goal_3 : separate_pair_entail_wit_12_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_selection_marks__pair_route_x _ _ _ _ _ _ _ _ i PreH27 ltac:(lia) ltac:(lia)) as (Hxs & Hys & Hmx & Hmark).
  pose proof (ball_stacks_length__pair_route_x _ _ PreH33) as Hlen.
  pose proof (ball_step_stacks__pair_route_x 50 m x y e (BallStacks b h) (BallStacks b1 h1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH3) as (Hsx & Hsy & Hse).
  rewrite PreH53 in Hsx.
  rewrite Zlength_sublist in Hsx by lia.
  replace (i+1-0-1) with i in Hsx by lia.
  rewrite Zsublist_Zsublist00 in Hsx by lia.
  replace (i-1+1) with i by lia. exact Hsx.
Qed.

Lemma proof_of_separate_pair_entail_wit_12_1_split_goal_4 : separate_pair_entail_wit_12_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  etransitivity; [|exact PreH49].
  eapply ball_prefix_transport__pair_route_x; eauto; lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_12_1_split_goal_5 : separate_pair_entail_wit_12_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply ball_frame_trans__pair_route_x; [exact PreH48|].
  eapply ball_step_frame__pair_route_x; [| |exact PreH3];
  rewrite (ball_stacks_length__pair_route_x _ _ PreH33); lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_12_1_split_goal_6 : separate_pair_entail_wit_12_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (k0+count_x+m-1-(i-1)) with (k+1) by lia.
  rewrite (ball_slice_extend__pair_route_x _ log log1 nil k0 k) by (auto; lia).  rewrite PreH5. unfold BallLogIn in *. apply Forall_app. split; [exact PreH47|].
  constructor.
  - exists x,y. split; [reflexivity|]. split.
    + left. reflexivity.
    + right. left. reflexivity.
  - constructor.
Qed.

Lemma proof_of_separate_pair_entail_wit_12_1_split_goal_7 : separate_pair_entail_wit_12_1_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (k0+count_x+m-1-(i-1)) with (k+1) by lia.
  rewrite (ball_slice_extend__pair_route_x _ log log1 nil k0 k) by (auto; lia).  rewrite PreH5. eapply ball_run_extend__pair_route_x; [exact PreH46|exact PreH3].
Qed.

Lemma proof_of_separate_pair_entail_wit_12_1_split_goal_8 : separate_pair_entail_wit_12_1_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH2.
  eapply ball_frame_trans__pair_route_x; [exact PreH43|].
  eapply ball_frame_trans__pair_route_x with (t:=replace_Znth x (Znth x h 0-1) h).
  - apply (ball_frame_replace__pair_route_x _ _ _ 0); simpl; auto;
    destruct PreH33 as (_ & _ & Hlen); lia.
  - apply (ball_frame_replace__pair_route_x _ _ _ 0); simpl; auto;
    rewrite Zlength_replace_Znth; destruct PreH33 as (_ & _ & Hlen); lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_12_1_split_goal_9 : separate_pair_entail_wit_12_1_split_goal_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_step_heights__pair_route_x 50 m x y e b h b1 h1 PreH33) as Hbounds.
  specialize (Hbounds ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH3 PreH2).
  tauto.

Qed.

Lemma proof_of_separate_pair_entail_wit_12_1_split_goal_10 : separate_pair_entail_wit_12_1_split_goal_10.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_step_heights__pair_route_x 50 m x y e b h b1 h1 PreH33) as Hbounds.
  specialize (Hbounds ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH3 PreH2).
  tauto.

Qed.

Lemma proof_of_separate_pair_entail_wit_12_1_split_goal_11 : separate_pair_entail_wit_12_1_split_goal_11.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_step_heights__pair_route_x 50 m x y e b h b1 h1 PreH33) as Hbounds.
  specialize (Hbounds ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH3 PreH2).
  tauto.

Qed.

Lemma proof_of_separate_pair_entail_wit_12_1_split_goal_12 : separate_pair_entail_wit_12_1_split_goal_12.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_step_heights__pair_route_x 50 m x y e b h b1 h1 PreH33) as Hbounds.
  specialize (Hbounds ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH3 PreH2).
  tauto.

Qed.

Lemma proof_of_separate_pair_entail_wit_12_1_split_goal_13 : separate_pair_entail_wit_12_1_split_goal_13.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_step_heights__pair_route_x 50 m x y e b h b1 h1 PreH33) as Hbounds.
  specialize (Hbounds ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH3 PreH2).
  tauto.

Qed.

Lemma proof_of_separate_pair_entail_wit_12_1_split_goal_14 : separate_pair_entail_wit_12_1_split_goal_14.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_step_heights__pair_route_x 50 m x y e b h b1 h1 PreH33) as Hbounds.
  specialize (Hbounds ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH3 PreH2).
  tauto.

Qed.

Lemma proof_of_separate_pair_entail_wit_12_1 : separate_pair_entail_wit_12_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_separate_pair_entail_wit_12_1_split_goal_1.
  - Goal_apply proof_of_separate_pair_entail_wit_12_1_split_goal_2.
  - Goal_apply proof_of_separate_pair_entail_wit_12_1_split_goal_3.
  - Goal_apply proof_of_separate_pair_entail_wit_12_1_split_goal_4.
  - Goal_apply proof_of_separate_pair_entail_wit_12_1_split_goal_5.
  - Goal_apply proof_of_separate_pair_entail_wit_12_1_split_goal_6.
  - Goal_apply proof_of_separate_pair_entail_wit_12_1_split_goal_7.
  - Goal_apply proof_of_separate_pair_entail_wit_12_1_split_goal_8.
  - Goal_apply proof_of_separate_pair_entail_wit_12_1_split_goal_9.
  - Goal_apply proof_of_separate_pair_entail_wit_12_1_split_goal_10.
  - Goal_apply proof_of_separate_pair_entail_wit_12_1_split_goal_11.
  - Goal_apply proof_of_separate_pair_entail_wit_12_1_split_goal_12.
  - Goal_apply proof_of_separate_pair_entail_wit_12_1_split_goal_13.
  - Goal_apply proof_of_separate_pair_entail_wit_12_1_split_goal_14.
Qed.

Lemma proof_of_separate_pair_entail_wit_12_2_split_goal_1 : separate_pair_entail_wit_12_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_selection_marks__pair_route_x _ _ _ _ _ _ _ _ i PreH27 ltac:(lia) ltac:(lia)) as (Hxs & Hys & Hmx & Hmark).
  assert (Znth i mx 0 = 0) as Hbit by (destruct Hmark; lia).
  pose proof (ball_stacks_length__pair_route_x _ _ PreH33) as Hlen.
  pose proof (ball_step_stacks__pair_route_x 50 m x e y (BallStacks b h) (BallStacks b1 h1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH3) as (Hsx & Hsy & Hse).
  pose proof (ball_marked_suffix_step__pair_route_x (Znth x (BallStacks b0 h0) nil) mx i m 0 ltac:(lia) ltac:(lia) ltac:(lia)) as Hr0.
  pose proof (ball_marked_suffix_step__pair_route_x (Znth x (BallStacks b0 h0) nil) mx i m 1 ltac:(lia) ltac:(lia) ltac:(lia)) as Hr1.
  rewrite Hbit in Hr0,Hr1. simpl in Hr0,Hr1.
  replace (i-1+1) with i by lia.  assert (Znth (Zlength (Znth x (BallStacks b h) nil)-1) (Znth x (BallStacks b h) nil) 0 = Znth i (Znth x (BallStacks b0 h0) nil) 0) as Htop.
  { rewrite PreH53. rewrite Zlength_sublist by lia.
    replace (i+1-0-1) with i by lia. rewrite Znth_sublist by lia.
    f_equal; lia. }
  rewrite Htop,PreH55 in Hsy. rewrite Hsy,Hr0. simpl.
  rewrite app_assoc. reflexivity.
Qed.

Lemma proof_of_separate_pair_entail_wit_12_2_split_goal_2 : separate_pair_entail_wit_12_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_selection_marks__pair_route_x _ _ _ _ _ _ _ _ i PreH27 ltac:(lia) ltac:(lia)) as (Hxs & Hys & Hmx & Hmark).
  assert (Znth i mx 0 = 0) as Hbit by (destruct Hmark; lia).
  pose proof (ball_stacks_length__pair_route_x _ _ PreH33) as Hlen.
  pose proof (ball_step_stacks__pair_route_x 50 m x e y (BallStacks b h) (BallStacks b1 h1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH3) as (Hsx & Hsy & Hse).
  pose proof (ball_marked_suffix_step__pair_route_x (Znth x (BallStacks b0 h0) nil) mx i m 0 ltac:(lia) ltac:(lia) ltac:(lia)) as Hr0.
  pose proof (ball_marked_suffix_step__pair_route_x (Znth x (BallStacks b0 h0) nil) mx i m 1 ltac:(lia) ltac:(lia) ltac:(lia)) as Hr1.
  rewrite Hbit in Hr0,Hr1. simpl in Hr0,Hr1.
  replace (i-1+1) with i by lia.
  rewrite Hse,PreH54,Hr1. reflexivity.

Qed.

Lemma proof_of_separate_pair_entail_wit_12_2_split_goal_3 : separate_pair_entail_wit_12_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_selection_marks__pair_route_x _ _ _ _ _ _ _ _ i PreH27 ltac:(lia) ltac:(lia)) as (Hxs & Hys & Hmx & Hmark).
  pose proof (ball_stacks_length__pair_route_x _ _ PreH33) as Hlen.
  pose proof (ball_step_stacks__pair_route_x 50 m x e y (BallStacks b h) (BallStacks b1 h1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH3) as (Hsx & Hsy & Hse).
  rewrite PreH53 in Hsx.
  rewrite Zlength_sublist in Hsx by lia.
  replace (i+1-0-1) with i in Hsx by lia.
  rewrite Zsublist_Zsublist00 in Hsx by lia.
  replace (i-1+1) with i by lia. exact Hsx.
Qed.

Lemma proof_of_separate_pair_entail_wit_12_2_split_goal_4 : separate_pair_entail_wit_12_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  etransitivity; [|exact PreH49].
  eapply ball_prefix_transport__pair_route_x; eauto; lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_12_2_split_goal_5 : separate_pair_entail_wit_12_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply ball_frame_trans__pair_route_x; [exact PreH48|].
  eapply ball_frame_mono__pair_route_x with (r:=(cons x (cons e (cons y nil)))).
  - unfold incl. intros p Hp. simpl in *. tauto.
  - eapply ball_step_frame__pair_route_x; [| |exact PreH3];
    rewrite (ball_stacks_length__pair_route_x _ _ PreH33); lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_12_2_split_goal_6 : separate_pair_entail_wit_12_2_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (k0+count_x+m-1-(i-1)) with (k+1) by lia.
  rewrite (ball_slice_extend__pair_route_x _ log log1 nil k0 k) by (auto; lia).  rewrite PreH5. unfold BallLogIn in *. apply Forall_app. split; [exact PreH47|].
  constructor.
  - exists x,e. split; [reflexivity|]. split.
    + left. reflexivity.
    + right. right. left. reflexivity.
  - constructor.
Qed.

Lemma proof_of_separate_pair_entail_wit_12_2_split_goal_7 : separate_pair_entail_wit_12_2_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (k0+count_x+m-1-(i-1)) with (k+1) by lia.
  rewrite (ball_slice_extend__pair_route_x _ log log1 nil k0 k) by (auto; lia).  rewrite PreH5. eapply ball_run_extend__pair_route_x; [exact PreH46|exact PreH3].
Qed.

Lemma proof_of_separate_pair_entail_wit_12_2_split_goal_8 : separate_pair_entail_wit_12_2_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH2.
  eapply ball_frame_trans__pair_route_x; [exact PreH43|].
  eapply ball_frame_trans__pair_route_x with (t:=replace_Znth x (Znth x h 0-1) h).
  - apply (ball_frame_replace__pair_route_x _ _ _ 0); simpl; auto;
    destruct PreH33 as (_ & _ & Hlen); lia.
  - apply (ball_frame_replace__pair_route_x _ _ _ 0); simpl; auto;
    rewrite Zlength_replace_Znth; destruct PreH33 as (_ & _ & Hlen); lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_12_2_split_goal_9 : separate_pair_entail_wit_12_2_split_goal_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_step_heights__pair_route_x 50 m x e y b h b1 h1 PreH33) as Hbounds.
  specialize (Hbounds ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH3 PreH2).
  tauto.

Qed.

Lemma proof_of_separate_pair_entail_wit_12_2_split_goal_10 : separate_pair_entail_wit_12_2_split_goal_10.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_step_heights__pair_route_x 50 m x e y b h b1 h1 PreH33) as Hbounds.
  specialize (Hbounds ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH3 PreH2).
  tauto.

Qed.

Lemma proof_of_separate_pair_entail_wit_12_2_split_goal_11 : separate_pair_entail_wit_12_2_split_goal_11.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_step_heights__pair_route_x 50 m x e y b h b1 h1 PreH33) as Hbounds.
  specialize (Hbounds ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH3 PreH2).
  tauto.

Qed.

Lemma proof_of_separate_pair_entail_wit_12_2_split_goal_12 : separate_pair_entail_wit_12_2_split_goal_12.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_step_heights__pair_route_x 50 m x e y b h b1 h1 PreH33) as Hbounds.
  specialize (Hbounds ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH3 PreH2).
  tauto.

Qed.

Lemma proof_of_separate_pair_entail_wit_12_2_split_goal_13 : separate_pair_entail_wit_12_2_split_goal_13.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_step_heights__pair_route_x 50 m x e y b h b1 h1 PreH33) as Hbounds.
  specialize (Hbounds ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH3 PreH2).
  tauto.

Qed.

Lemma proof_of_separate_pair_entail_wit_12_2_split_goal_14 : separate_pair_entail_wit_12_2_split_goal_14.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_step_heights__pair_route_x 50 m x e y b h b1 h1 PreH33) as Hbounds.
  specialize (Hbounds ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH3 PreH2).
  tauto.

Qed.

Lemma proof_of_separate_pair_entail_wit_12_2 : separate_pair_entail_wit_12_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_separate_pair_entail_wit_12_2_split_goal_1.
  - Goal_apply proof_of_separate_pair_entail_wit_12_2_split_goal_2.
  - Goal_apply proof_of_separate_pair_entail_wit_12_2_split_goal_3.
  - Goal_apply proof_of_separate_pair_entail_wit_12_2_split_goal_4.
  - Goal_apply proof_of_separate_pair_entail_wit_12_2_split_goal_5.
  - Goal_apply proof_of_separate_pair_entail_wit_12_2_split_goal_6.
  - Goal_apply proof_of_separate_pair_entail_wit_12_2_split_goal_7.
  - Goal_apply proof_of_separate_pair_entail_wit_12_2_split_goal_8.
  - Goal_apply proof_of_separate_pair_entail_wit_12_2_split_goal_9.
  - Goal_apply proof_of_separate_pair_entail_wit_12_2_split_goal_10.
  - Goal_apply proof_of_separate_pair_entail_wit_12_2_split_goal_11.
  - Goal_apply proof_of_separate_pair_entail_wit_12_2_split_goal_12.
  - Goal_apply proof_of_separate_pair_entail_wit_12_2_split_goal_13.
  - Goal_apply proof_of_separate_pair_entail_wit_12_2_split_goal_14.
Qed.

Lemma proof_of_separate_pair_entail_wit_13_split_goal_1 : separate_pair_entail_wit_13_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = -1) by lia. subst i.
  replace (-1+1) with 0 in * by lia.
  rewrite PreH45.
  assert (Zlength (BallMarkedPart (Znth x (BallStacks b0 h0) nil) mx 0 m 0) = m-count_x) as Hlen by (unfold BallSelection in PreH17; tauto).
  rewrite sublist_self by lia. reflexivity.
Qed.

Lemma proof_of_separate_pair_entail_wit_13_split_goal_2 : separate_pair_entail_wit_13_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = -1) by lia. subst i.
  replace (-1+1) with 0 in * by lia.
  exact PreH44.
Qed.

Lemma proof_of_separate_pair_entail_wit_13_split_goal_3 : separate_pair_entail_wit_13_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = -1) by lia. subst i.
  rewrite PreH43. rewrite !Zsublist_nil by lia. reflexivity.
Qed.

Lemma proof_of_separate_pair_entail_wit_13_split_goal_4 : separate_pair_entail_wit_13_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = -1) by lia. subst i.
  replace (-1 + 1) with 0 in * by lia.
  replace (k0 + count_x + m + 0) with k by lia.
  assumption.
Qed.

Lemma proof_of_separate_pair_entail_wit_13_split_goal_5 : separate_pair_entail_wit_13_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = -1) by lia. subst i.
  replace (-1 + 1) with 0 in * by lia.
  replace (k0 + count_x + m + 0) with k by lia.
  assumption.
Qed.

Lemma proof_of_separate_pair_entail_wit_13 : separate_pair_entail_wit_13.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_separate_pair_entail_wit_13_split_goal_1.
  - Goal_apply proof_of_separate_pair_entail_wit_13_split_goal_2.
  - Goal_apply proof_of_separate_pair_entail_wit_13_split_goal_3.
  - Goal_apply proof_of_separate_pair_entail_wit_13_split_goal_4.
  - Goal_apply proof_of_separate_pair_entail_wit_13_split_goal_5.
Qed.

Lemma proof_of_separate_pair_entail_wit_14_split_goal_1 : separate_pair_entail_wit_14_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_stacks_length__pair_restore_unmarked b h PreH33) as LS.
  pose proof PreH27 as SEL. unfold BallSelection in SEL.
  assert (LA : Zlength (BallMarkedPart (Znth x (BallStacks b0 h0) (@nil Z)) mx 0 m 0) = m-count_x) by tauto.
  eapply (proj1 (ball_restore_unmarked_step__pair_restore_unmarked 50 m x y e
    (BallStacks b h) (BallStacks b1 h1)
    (BallMarkedPart (Znth x (BallStacks b0 h0) (@nil Z)) mx 0 m 0)
    (app (sublist 0 (m-count_x) (Znth y (BallStacks b0 h0) (@nil Z)))
      (rev (BallMarkedPart (Znth x (BallStacks b0 h0) (@nil Z)) mx 0 m 1)))
    (rev (sublist (m-count_x) m (Znth y (BallStacks b0 h0) (@nil Z)))) i (m-count_x)
    LS ltac:(lia) ltac:(lia) ltac:(lia) PreH22 PreH23 PreH24 LA ltac:(lia)
    PreH53 PreH54 PreH55 PreH3)).
Qed.

Lemma proof_of_separate_pair_entail_wit_14_split_goal_2 : separate_pair_entail_wit_14_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_stacks_length__pair_restore_unmarked b h PreH33) as LS.
  pose proof PreH27 as SEL. unfold BallSelection in SEL.
  assert (LA : Zlength (BallMarkedPart (Znth x (BallStacks b0 h0) (@nil Z)) mx 0 m 0) = m-count_x) by tauto.
  eapply (proj1 (proj2 (ball_restore_unmarked_step__pair_restore_unmarked 50 m x y e
    (BallStacks b h) (BallStacks b1 h1)
    (BallMarkedPart (Znth x (BallStacks b0 h0) (@nil Z)) mx 0 m 0)
    (app (sublist 0 (m-count_x) (Znth y (BallStacks b0 h0) (@nil Z)))
      (rev (BallMarkedPart (Znth x (BallStacks b0 h0) (@nil Z)) mx 0 m 1)))
    (rev (sublist (m-count_x) m (Znth y (BallStacks b0 h0) (@nil Z)))) i (m-count_x)
    LS ltac:(lia) ltac:(lia) ltac:(lia) PreH22 PreH23 PreH24 LA ltac:(lia)
    PreH53 PreH54 PreH55 PreH3))).
Qed.

Lemma proof_of_separate_pair_entail_wit_14_split_goal_3 : separate_pair_entail_wit_14_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_stacks_length__pair_restore_unmarked b h PreH33) as LS.
  pose proof PreH27 as SEL. unfold BallSelection in SEL.
  assert (LA : Zlength (BallMarkedPart (Znth x (BallStacks b0 h0) (@nil Z)) mx 0 m 0) = m-count_x) by tauto.
  eapply (proj2 (proj2 (ball_restore_unmarked_step__pair_restore_unmarked 50 m x y e
    (BallStacks b h) (BallStacks b1 h1)
    (BallMarkedPart (Znth x (BallStacks b0 h0) (@nil Z)) mx 0 m 0)
    (app (sublist 0 (m-count_x) (Znth y (BallStacks b0 h0) (@nil Z)))
      (rev (BallMarkedPart (Znth x (BallStacks b0 h0) (@nil Z)) mx 0 m 1)))
    (rev (sublist (m-count_x) m (Znth y (BallStacks b0 h0) (@nil Z)))) i (m-count_x)
    LS ltac:(lia) ltac:(lia) ltac:(lia) PreH22 PreH23 PreH24 LA ltac:(lia)
    PreH53 PreH54 PreH55 PreH3))).
Qed.

Lemma proof_of_separate_pair_entail_wit_14_split_goal_4 : separate_pair_entail_wit_14_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  transitivity (sublist 0 k0 log); [|exact PreH49].
  eapply ball_prefix_restrict__pair_restore_unmarked; eauto; lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_14_split_goal_5 : separate_pair_entail_wit_14_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply ball_frame_trans__pair_restore_unmarked; [exact PreH48|].
  eapply (ball_step_frame__pair_restore_unmarked 50 m e x
    (cons x (cons y (cons e (@nil Z)))) (BallStacks b h) (BallStacks b1 h1)); eauto;
    try (apply ball_stacks_length__pair_restore_unmarked; exact PreH33);
    simpl; intuition lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_14_split_goal_6 : separate_pair_entail_wit_14_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (k0+count_x+m+(i+1)) with (k+1) by lia.
  eapply (ball_log_extend__pair_restore_unmarked
    (cons x (cons y (cons e (@nil Z)))) log log1 k0 k e x);
    eauto; try lia; simpl; auto.
Qed.

Lemma proof_of_separate_pair_entail_wit_14_split_goal_7 : separate_pair_entail_wit_14_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (k0+count_x+m+(i+1)) with (k+1) by lia.
  eapply (ball_run_extend__pair_restore_unmarked 50 m
    (BallStacks b0 h0) (BallStacks b h) (BallStacks b1 h1)
    log log1 k0 k (cons e (cons x (@nil Z)))); eauto; lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_14_split_goal_8 : separate_pair_entail_wit_14_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH2.
  eapply ball_frame_trans__pair_restore_unmarked; [exact PreH43|].
  eapply ball_frame_trans__pair_restore_unmarked with
    (t := replace_Znth e (Znth e h 0 - 1) h).
  - apply ball_frame_replace__pair_restore_unmarked; simpl; auto.
    destruct PreH33 as (? & ? & ?). lia.
  - apply ball_frame_replace__pair_restore_unmarked; simpl; auto.
    rewrite Zlength_replace_Znth. destruct PreH33 as (? & ? & ?). lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_14_split_goal_9 : separate_pair_entail_wit_14_split_goal_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH2.
  unfold BallStorage in PreH33. destruct PreH33 as (BL & BR & HL).
  repeat rewrite Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia).
  try rewrite Znth_replace_Znth_Same by (rewrite ?Zlength_replace_Znth; lia).
  lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_14_split_goal_10 : separate_pair_entail_wit_14_split_goal_10.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof PreH27 as SEL. unfold BallSelection in SEL.
  assert (LA : Zlength (BallMarkedPart (Znth x (BallStacks b0 h0) (@nil Z)) mx 0 m 0) = m-count_x) by tauto.
  pose proof (ball_call_heights__pair_restore_unmarked b h x e
    (BallMarkedPart (Znth x (BallStacks b0 h0) (@nil Z)) mx 0 m 0)
    (rev (sublist (m-count_x) m (Znth y (BallStacks b0 h0) (@nil Z))))
    i (m-count_x) m PreH33 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    PreH13 LA ltac:(lia) ltac:(lia) PreH53 PreH55) as CALL.
  rewrite PreH2.
  unfold BallStorage in PreH33. destruct PreH33 as (BL & BR & HL).
  repeat rewrite Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia).
  try rewrite Znth_replace_Znth_Same by (rewrite ?Zlength_replace_Znth; lia).
  lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_14_split_goal_11 : separate_pair_entail_wit_14_split_goal_11.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH2.
  unfold BallStorage in PreH33. destruct PreH33 as (BL & BR & HL).
  repeat rewrite Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia).
  try rewrite Znth_replace_Znth_Same by (rewrite ?Zlength_replace_Znth; lia).
  lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_14_split_goal_12 : separate_pair_entail_wit_14_split_goal_12.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH2.
  unfold BallStorage in PreH33. destruct PreH33 as (BL & BR & HL).
  repeat rewrite Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia).
  try rewrite Znth_replace_Znth_Same by (rewrite ?Zlength_replace_Znth; lia).
  lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_14_split_goal_13 : separate_pair_entail_wit_14_split_goal_13.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof PreH27 as SEL. unfold BallSelection in SEL.
  assert (LA : Zlength (BallMarkedPart (Znth x (BallStacks b0 h0) (@nil Z)) mx 0 m 0) = m-count_x) by tauto.
  pose proof (ball_call_heights__pair_restore_unmarked b h x e
    (BallMarkedPart (Znth x (BallStacks b0 h0) (@nil Z)) mx 0 m 0)
    (rev (sublist (m-count_x) m (Znth y (BallStacks b0 h0) (@nil Z))))
    i (m-count_x) m PreH33 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    PreH13 LA ltac:(lia) ltac:(lia) PreH53 PreH55) as CALL.
  rewrite PreH2.
  unfold BallStorage in PreH33. destruct PreH33 as (BL & BR & HL).
  repeat rewrite Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia).
  try rewrite Znth_replace_Znth_Same by (rewrite ?Zlength_replace_Znth; lia).
  lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_14_split_goal_14 : separate_pair_entail_wit_14_split_goal_14.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH2.
  unfold BallStorage in PreH33. destruct PreH33 as (BL & BR & HL).
  repeat rewrite Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia).
  try rewrite Znth_replace_Znth_Same by (rewrite ?Zlength_replace_Znth; lia).
  lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_14 : separate_pair_entail_wit_14.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_separate_pair_entail_wit_14_split_goal_1.
  - Goal_apply proof_of_separate_pair_entail_wit_14_split_goal_2.
  - Goal_apply proof_of_separate_pair_entail_wit_14_split_goal_3.
  - Goal_apply proof_of_separate_pair_entail_wit_14_split_goal_4.
  - Goal_apply proof_of_separate_pair_entail_wit_14_split_goal_5.
  - Goal_apply proof_of_separate_pair_entail_wit_14_split_goal_6.
  - Goal_apply proof_of_separate_pair_entail_wit_14_split_goal_7.
  - Goal_apply proof_of_separate_pair_entail_wit_14_split_goal_8.
  - Goal_apply proof_of_separate_pair_entail_wit_14_split_goal_9.
  - Goal_apply proof_of_separate_pair_entail_wit_14_split_goal_10.
  - Goal_apply proof_of_separate_pair_entail_wit_14_split_goal_11.
  - Goal_apply proof_of_separate_pair_entail_wit_14_split_goal_12.
  - Goal_apply proof_of_separate_pair_entail_wit_14_split_goal_13.
  - Goal_apply proof_of_separate_pair_entail_wit_14_split_goal_14.
Qed.

Lemma proof_of_separate_pair_entail_wit_15_split_goal_1 : separate_pair_entail_wit_15_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (HI : i = m-count_x) by lia. rewrite PreH45,HI.
  rewrite (ball_sublist_empty__pair_restore_unmarked
    (BallMarkedPart (Znth x (BallStacks b0 h0) (@nil Z)) mx 0 m 0)
    (m-count_x) (m-count_x) ltac:(lia)). simpl. apply app_nil_r.
Qed.

Lemma proof_of_separate_pair_entail_wit_15_split_goal_2 : separate_pair_entail_wit_15_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH44. f_equal. f_equal. symmetry. apply sublist_self.
  unfold BallSelection in PreH17. intuition lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_15_split_goal_3 : separate_pair_entail_wit_15_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (HI : i = m-count_x) by lia.
  rewrite PreH43,HI. rewrite (ball_sublist_empty__pair_restore_unmarked
    (BallMarkedPart (Znth x (BallStacks b0 h0) (@nil Z)) mx 0 m 1)
    0 0 ltac:(lia)).
  rewrite app_nil_r. apply sublist_self. unfold BallSelection in PreH17. intuition lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_15_split_goal_4 : separate_pair_entail_wit_15_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (k0+2*m+0) with k by lia. exact PreH37.
Qed.

Lemma proof_of_separate_pair_entail_wit_15_split_goal_5 : separate_pair_entail_wit_15_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (k0+2*m+0) with k by lia. exact PreH36.
Qed.

Lemma proof_of_separate_pair_entail_wit_15 : separate_pair_entail_wit_15.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_separate_pair_entail_wit_15_split_goal_1.
  - Goal_apply proof_of_separate_pair_entail_wit_15_split_goal_2.
  - Goal_apply proof_of_separate_pair_entail_wit_15_split_goal_3.
  - Goal_apply proof_of_separate_pair_entail_wit_15_split_goal_4.
  - Goal_apply proof_of_separate_pair_entail_wit_15_split_goal_5.
Qed.

Lemma proof_of_separate_pair_entail_wit_16_split_goal_1 : separate_pair_entail_wit_16_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || auto).
  pose proof (ball_step_effect__pair_restore_marked 50 m y x
    (BallStacks b h) (BallStacks b1 h1)
    (ball_stacks_length__pair_restore_marked b h PreH33)
    ltac:(lia) ltac:(lia) ltac:(lia) PreH3) as (Es & Ed & Ef & Eo).
  rewrite (Eo e ltac:(lia) ltac:(lia) ltac:(lia)). exact PreH55.
Qed.

Lemma proof_of_separate_pair_entail_wit_16_split_goal_2 : separate_pair_entail_wit_16_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || auto).
  pose proof (ball_restore_marked_step__pair_restore_marked 50 m x y
    (BallStacks b h) (BallStacks b1 h1)
    (BallMarkedPart (Znth x (BallStacks b0 h0) (@nil Z)) mx 0 m 0)
    (BallMarkedPart (Znth x (BallStacks b0 h0) (@nil Z)) mx 0 m 1)
    (sublist 0 (m-count_x) (Znth y (BallStacks b0 h0) (@nil Z))) count_x i
    (ball_stacks_length__pair_restore_marked b h PreH33)
    ltac:(lia) ltac:(lia) PreH22 ltac:(lia)
    ltac:(unfold BallSelection in PreH27; intuition lia) PreH53 PreH54 PreH3)
    as (Hsrc & Hdst).
  exact Hsrc.
Qed.

Lemma proof_of_separate_pair_entail_wit_16_split_goal_3 : separate_pair_entail_wit_16_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || auto).
  pose proof (ball_restore_marked_step__pair_restore_marked 50 m x y
    (BallStacks b h) (BallStacks b1 h1)
    (BallMarkedPart (Znth x (BallStacks b0 h0) (@nil Z)) mx 0 m 0)
    (BallMarkedPart (Znth x (BallStacks b0 h0) (@nil Z)) mx 0 m 1)
    (sublist 0 (m-count_x) (Znth y (BallStacks b0 h0) (@nil Z))) count_x i
    (ball_stacks_length__pair_restore_marked b h PreH33)
    ltac:(lia) ltac:(lia) PreH22 ltac:(lia)
    ltac:(unfold BallSelection in PreH27; intuition lia) PreH53 PreH54 PreH3)
    as (Hsrc & Hdst).
  exact Hdst.
Qed.

Lemma proof_of_separate_pair_entail_wit_16_split_goal_4 : separate_pair_entail_wit_16_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || auto).
  rewrite (ball_prefix_restrict__pair_restore_marked log1 log k0 k ltac:(lia) PreH4).
  exact PreH49.
Qed.

Lemma proof_of_separate_pair_entail_wit_16_split_goal_5 : separate_pair_entail_wit_16_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || auto).
  pose proof (ball_step_effect__pair_restore_marked 50 m y x
    (BallStacks b h) (BallStacks b1 h1)
    (ball_stacks_length__pair_restore_marked b h PreH33)
    ltac:(lia) ltac:(lia) ltac:(lia) PreH3) as (Es & Ed & Ef & Eo).
  eapply ball_frame_trans__pair_restore_marked; [exact PreH48|].
  eapply ball_frame_mono__pair_restore_marked; [|exact Ef].
  intros p Hp. simpl in *. tauto.
Qed.

Lemma proof_of_separate_pair_entail_wit_16_split_goal_6 : separate_pair_entail_wit_16_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || auto).
  replace (k0+2*m+(i+1)) with (k+1) by lia.
  rewrite (ball_log_extend_slice__pair_restore_marked log log1 k0 k
    (cons y (cons x (@nil Z))) ltac:(lia) ltac:(lia) PreH4 PreH5).
  apply ball_log_in_app__pair_restore_marked; [exact PreH47|].
  unfold BallLogIn. constructor; [|constructor].
  exists y, x. simpl. tauto.
Qed.

Lemma proof_of_separate_pair_entail_wit_16_split_goal_7 : separate_pair_entail_wit_16_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || auto).
  replace (k0+2*m+(i+1)) with (k+1) by lia.
  eapply ball_run_extend__pair_restore_marked; eauto; lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_16_split_goal_8 : separate_pair_entail_wit_16_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || auto).
  assert (Hh : Zlength h = 52) by (unfold BallStorage in PreH33; tauto).
  rewrite PreH2.
  eapply ball_frame_trans__pair_restore_marked; [exact PreH43|].
  eapply ball_frame_trans__pair_restore_marked with
    (t:=replace_Znth y (Znth y h 0-1) h).
  - apply ball_frame_replace__pair_restore_marked; [lia|simpl; tauto].
  - apply ball_frame_replace__pair_restore_marked;
      [rewrite Zlength_replace_Znth; lia|simpl; tauto].
Qed.

Lemma proof_of_separate_pair_entail_wit_16_split_goal_9 : separate_pair_entail_wit_16_split_goal_9.
Proof.
  LLM_pre_process ltac:(lia || auto).
  assert (Hh : Zlength h = 52) by (unfold BallStorage in PreH33; tauto).
  rewrite PreH2.
  repeat first [rewrite Znth_replace_Znth_Same by (rewrite ?Zlength_replace_Znth; lia)
    |rewrite Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia)].
  lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_16_split_goal_10 : separate_pair_entail_wit_16_split_goal_10.
Proof.
  LLM_pre_process ltac:(lia || auto).
  assert (Hh : Zlength h = 52) by (unfold BallStorage in PreH33; tauto).
  rewrite PreH2.
  repeat first [rewrite Znth_replace_Znth_Same by (rewrite ?Zlength_replace_Znth; lia)
    |rewrite Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia)].
  lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_16_split_goal_11 : separate_pair_entail_wit_16_split_goal_11.
Proof.
  LLM_pre_process ltac:(lia || auto).
  assert (Hh : Zlength h = 52) by (unfold BallStorage in PreH33; tauto).
  rewrite PreH2.
  repeat first [rewrite Znth_replace_Znth_Same by (rewrite ?Zlength_replace_Znth; lia)
    |rewrite Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia)].
  lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_16_split_goal_12 : separate_pair_entail_wit_16_split_goal_12.
Proof.
  LLM_pre_process ltac:(lia || auto).
  assert (Hheights : Znth x h 0 = m-count_x+i /\ Znth y h 0 = m-i).
  { eapply ball_restore_marked_heights__pair_restore_marked with
      (U:=BallMarkedPart (Znth x (BallStacks b0 h0) (@nil Z)) mx 0 m 0)
      (A:=BallMarkedPart (Znth x (BallStacks b0 h0) (@nil Z)) mx 0 m 1)
      (B:=Znth y (BallStacks b0 h0) (@nil Z));
      eauto; try lia; unfold BallSelection in PreH27; tauto. }
  destruct Hheights as (Hxheight & Hyheight).
  assert (Hh : Zlength h = 52) by (unfold BallStorage in PreH33; tauto).
  rewrite PreH2.
  repeat first [rewrite Znth_replace_Znth_Same by (rewrite ?Zlength_replace_Znth; lia)
    |rewrite Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia)].
  lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_16_split_goal_13 : separate_pair_entail_wit_16_split_goal_13.
Proof.
  LLM_pre_process ltac:(lia || auto).
  assert (Hheights : Znth x h 0 = m-count_x+i /\ Znth y h 0 = m-i).
  { eapply ball_restore_marked_heights__pair_restore_marked with
      (U:=BallMarkedPart (Znth x (BallStacks b0 h0) (@nil Z)) mx 0 m 0)
      (A:=BallMarkedPart (Znth x (BallStacks b0 h0) (@nil Z)) mx 0 m 1)
      (B:=Znth y (BallStacks b0 h0) (@nil Z));
      eauto; try lia; unfold BallSelection in PreH27; tauto. }
  destruct Hheights as (Hxheight & Hyheight).
  assert (Hh : Zlength h = 52) by (unfold BallStorage in PreH33; tauto).
  rewrite PreH2.
  repeat first [rewrite Znth_replace_Znth_Same by (rewrite ?Zlength_replace_Znth; lia)
    |rewrite Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia)].
  lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_16_split_goal_14 : separate_pair_entail_wit_16_split_goal_14.
Proof.
  LLM_pre_process ltac:(lia || auto).
  assert (Hh : Zlength h = 52) by (unfold BallStorage in PreH33; tauto).
  rewrite PreH2.
  repeat first [rewrite Znth_replace_Znth_Same by (rewrite ?Zlength_replace_Znth; lia)
    |rewrite Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia)].
  lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_16 : separate_pair_entail_wit_16.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_separate_pair_entail_wit_16_split_goal_1.
  - Goal_apply proof_of_separate_pair_entail_wit_16_split_goal_2.
  - Goal_apply proof_of_separate_pair_entail_wit_16_split_goal_3.
  - Goal_apply proof_of_separate_pair_entail_wit_16_split_goal_4.
  - Goal_apply proof_of_separate_pair_entail_wit_16_split_goal_5.
  - Goal_apply proof_of_separate_pair_entail_wit_16_split_goal_6.
  - Goal_apply proof_of_separate_pair_entail_wit_16_split_goal_7.
  - Goal_apply proof_of_separate_pair_entail_wit_16_split_goal_8.
  - Goal_apply proof_of_separate_pair_entail_wit_16_split_goal_9.
  - Goal_apply proof_of_separate_pair_entail_wit_16_split_goal_10.
  - Goal_apply proof_of_separate_pair_entail_wit_16_split_goal_11.
  - Goal_apply proof_of_separate_pair_entail_wit_16_split_goal_12.
  - Goal_apply proof_of_separate_pair_entail_wit_16_split_goal_13.
  - Goal_apply proof_of_separate_pair_entail_wit_16_split_goal_14.
Qed.

Lemma proof_of_separate_pair_entail_wit_17_split_goal_1 : separate_pair_entail_wit_17_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || auto).
  assert (Hys : Zlength (Znth y (BallStacks b0 h0) (@nil Z)) = m)
    by (unfold BallSelection in PreH17; tauto).
  rewrite sublist_self by (rewrite Zlength_sublist by lia; lia).
  exact PreH45.
Qed.

Lemma proof_of_separate_pair_entail_wit_17_split_goal_2 : separate_pair_entail_wit_17_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || auto).
  assert (Hi : i = count_x) by lia. subst i.
  rewrite (Zsublist_nil _ count_x count_x ltac:(lia)) in PreH44.
  simpl in PreH44. try rewrite app_nil_r in PreH44.
  rewrite (Zsublist_nil _ 0 0 ltac:(lia)).
  rewrite app_nil_r. exact PreH44.
Qed.

Lemma proof_of_separate_pair_entail_wit_17_split_goal_3 : separate_pair_entail_wit_17_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || auto).
  assert (Hi : i = count_x) by lia. subst i.
  rewrite sublist_self in PreH43 by (unfold BallSelection in PreH17; intuition lia).
  exact PreH43.
Qed.

Lemma proof_of_separate_pair_entail_wit_17_split_goal_4 : separate_pair_entail_wit_17_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || auto).
  all: replace (k0 + 2 * m + count_x + 0) with k by lia.
  all: assumption.
Qed.

Lemma proof_of_separate_pair_entail_wit_17_split_goal_5 : separate_pair_entail_wit_17_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || auto).
  all: replace (k0 + 2 * m + count_x + 0) with k by lia.
  all: assumption.
Qed.

Lemma proof_of_separate_pair_entail_wit_17 : separate_pair_entail_wit_17.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_separate_pair_entail_wit_17_split_goal_1.
  - Goal_apply proof_of_separate_pair_entail_wit_17_split_goal_2.
  - Goal_apply proof_of_separate_pair_entail_wit_17_split_goal_3.
  - Goal_apply proof_of_separate_pair_entail_wit_17_split_goal_4.
  - Goal_apply proof_of_separate_pair_entail_wit_17_split_goal_5.
Qed.

Lemma proof_of_separate_pair_entail_wit_18_split_goal_1 : separate_pair_entail_wit_18_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Zlength (Znth y (BallStacks b0 h0) (@nil Z)) = m) as Hys.
  { unfold BallSelection in PreH27. tauto. }
  assert (Zlength (sublist (m-count_x) m (Znth y (BallStacks b0 h0) (@nil Z))) = count_x) as Hsuffix.
  { rewrite Zlength_sublist by lia. lia. }
  pose proof (ball_stacks_length__pair_restore_y b h PreH33) as Hslen.
  pose proof (ball_restore_y_step__pair_restore_y m x y e i count_x
    (sublist (m-count_x) m (Znth y (BallStacks b0 h0) (@nil Z)))
    (BallStacks b h) (BallStacks b1 h1)
    ltac:(lia) ltac:(lia) ltac:(lia) PreH22 PreH23 PreH24
    ltac:(lia) ltac:(lia) PreH55 PreH3) as Htrans.
  tauto.
Qed.

Lemma proof_of_separate_pair_entail_wit_18_split_goal_2 : separate_pair_entail_wit_18_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Zlength (Znth y (BallStacks b0 h0) (@nil Z)) = m) as Hys.
  { unfold BallSelection in PreH27. tauto. }
  assert (Zlength (sublist (m-count_x) m (Znth y (BallStacks b0 h0) (@nil Z))) = count_x) as Hsuffix.
  { rewrite Zlength_sublist by lia. lia. }
  pose proof (ball_stacks_length__pair_restore_y b h PreH33) as Hslen.
  pose proof (ball_restore_y_step__pair_restore_y m x y e i count_x
    (sublist (m-count_x) m (Znth y (BallStacks b0 h0) (@nil Z)))
    (BallStacks b h) (BallStacks b1 h1)
    ltac:(lia) ltac:(lia) ltac:(lia) PreH22 PreH23 PreH24
    ltac:(lia) ltac:(lia) PreH55 PreH3) as Htrans.
  destruct Htrans as [_ [Hy _]]. rewrite Hy, PreH54.
  rewrite <- app_assoc. f_equal. symmetry.
  apply ball_prefix_snoc__pair_restore_y. lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_18_split_goal_3 : separate_pair_entail_wit_18_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Zlength (Znth y (BallStacks b0 h0) (@nil Z)) = m) as Hys.
  { unfold BallSelection in PreH27. tauto. }
  assert (Zlength (sublist (m-count_x) m (Znth y (BallStacks b0 h0) (@nil Z))) = count_x) as Hsuffix.
  { rewrite Zlength_sublist by lia. lia. }
  pose proof (ball_stacks_length__pair_restore_y b h PreH33) as Hslen.
  pose proof (ball_restore_y_step__pair_restore_y m x y e i count_x
    (sublist (m-count_x) m (Znth y (BallStacks b0 h0) (@nil Z)))
    (BallStacks b h) (BallStacks b1 h1)
    ltac:(lia) ltac:(lia) ltac:(lia) PreH22 PreH23 PreH24
    ltac:(lia) ltac:(lia) PreH55 PreH3) as Htrans.
  destruct Htrans as [_ [_ Hx]]. rewrite Hx. exact PreH53.
Qed.

Lemma proof_of_separate_pair_entail_wit_18_split_goal_4 : separate_pair_entail_wit_18_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  transitivity (sublist 0 k0 log); [|exact PreH49].
  eapply ball_prefix_restrict__pair_restore_y; eauto; lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_18_split_goal_5 : separate_pair_entail_wit_18_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_stacks_length__pair_restore_y b h PreH33) as Hlen.
  eapply ball_frame_trans__pair_restore_y; [exact PreH48|].
  eapply (ball_step_frame__pair_restore_y 50 m e y (BallStacks b h) (BallStacks b1 h1));
    try exact PreH3; simpl; auto; lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_18_split_goal_6 : separate_pair_entail_wit_18_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (k0+2*m+count_x+(i+1)) with (k+1) by lia.
  eapply (ball_log_extend__pair_restore_y (x::y::e::nil) log log1 k0 k e y);
    eauto; try lia; simpl; tauto.
Qed.

Lemma proof_of_separate_pair_entail_wit_18_split_goal_7 : separate_pair_entail_wit_18_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (k0+2*m+count_x+(i+1)) with (k+1) by lia.
  eapply (ball_run_extend__pair_restore_y 50 m (BallStacks b0 h0) (BallStacks b h)
    (BallStacks b1 h1) log log1 k0 k (e::y::nil)); eauto; lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_18_split_goal_8 : separate_pair_entail_wit_18_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH33 as [Hb [Hr Hh]]. rewrite PreH2.
  eapply ball_frame_trans__pair_restore_y; [exact PreH43|].
  eapply ball_frame_trans__pair_restore_y with (u:=replace_Znth e (Znth e h 0-1) h).
  - apply ball_frame_replace__pair_restore_y; simpl; auto; lia.
  - apply ball_frame_replace__pair_restore_y; simpl; auto.
    rewrite Zlength_replace_Znth. lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_18_split_goal_9 : separate_pair_entail_wit_18_split_goal_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_height_step_bounds__pair_restore_y b h h1 (BallStacks b1 h1)
    m x y e PreH33 ltac:(lia) ltac:(lia) ltac:(lia)
    PreH22 PreH23 PreH24 PreH13 ltac:(lia) ltac:(lia) ltac:(lia) PreH2 PreH3) as Hbds.
  tauto.
Qed.

Lemma proof_of_separate_pair_entail_wit_18_split_goal_10 : separate_pair_entail_wit_18_split_goal_10.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_height_step_bounds__pair_restore_y b h h1 (BallStacks b1 h1)
    m x y e PreH33 ltac:(lia) ltac:(lia) ltac:(lia)
    PreH22 PreH23 PreH24 PreH13 ltac:(lia) ltac:(lia) ltac:(lia) PreH2 PreH3) as Hbds.
  tauto.
Qed.

Lemma proof_of_separate_pair_entail_wit_18_split_goal_11 : separate_pair_entail_wit_18_split_goal_11.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_height_step_bounds__pair_restore_y b h h1 (BallStacks b1 h1)
    m x y e PreH33 ltac:(lia) ltac:(lia) ltac:(lia)
    PreH22 PreH23 PreH24 PreH13 ltac:(lia) ltac:(lia) ltac:(lia) PreH2 PreH3) as Hbds.
  tauto.
Qed.

Lemma proof_of_separate_pair_entail_wit_18_split_goal_12 : separate_pair_entail_wit_18_split_goal_12.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_height_step_bounds__pair_restore_y b h h1 (BallStacks b1 h1)
    m x y e PreH33 ltac:(lia) ltac:(lia) ltac:(lia)
    PreH22 PreH23 PreH24 PreH13 ltac:(lia) ltac:(lia) ltac:(lia) PreH2 PreH3) as Hbds.
  tauto.
Qed.

Lemma proof_of_separate_pair_entail_wit_18_split_goal_13 : separate_pair_entail_wit_18_split_goal_13.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_height_step_bounds__pair_restore_y b h h1 (BallStacks b1 h1)
    m x y e PreH33 ltac:(lia) ltac:(lia) ltac:(lia)
    PreH22 PreH23 PreH24 PreH13 ltac:(lia) ltac:(lia) ltac:(lia) PreH2 PreH3) as Hbds.
  tauto.
Qed.

Lemma proof_of_separate_pair_entail_wit_18_split_goal_14 : separate_pair_entail_wit_18_split_goal_14.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_height_step_bounds__pair_restore_y b h h1 (BallStacks b1 h1)
    m x y e PreH33 ltac:(lia) ltac:(lia) ltac:(lia)
    PreH22 PreH23 PreH24 PreH13 ltac:(lia) ltac:(lia) ltac:(lia) PreH2 PreH3) as Hbds.
  tauto.
Qed.

Lemma proof_of_separate_pair_entail_wit_18 : separate_pair_entail_wit_18.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_separate_pair_entail_wit_18_split_goal_1.
  - Goal_apply proof_of_separate_pair_entail_wit_18_split_goal_2.
  - Goal_apply proof_of_separate_pair_entail_wit_18_split_goal_3.
  - Goal_apply proof_of_separate_pair_entail_wit_18_split_goal_4.
  - Goal_apply proof_of_separate_pair_entail_wit_18_split_goal_5.
  - Goal_apply proof_of_separate_pair_entail_wit_18_split_goal_6.
  - Goal_apply proof_of_separate_pair_entail_wit_18_split_goal_7.
  - Goal_apply proof_of_separate_pair_entail_wit_18_split_goal_8.
  - Goal_apply proof_of_separate_pair_entail_wit_18_split_goal_9.
  - Goal_apply proof_of_separate_pair_entail_wit_18_split_goal_10.
  - Goal_apply proof_of_separate_pair_entail_wit_18_split_goal_11.
  - Goal_apply proof_of_separate_pair_entail_wit_18_split_goal_12.
  - Goal_apply proof_of_separate_pair_entail_wit_18_split_goal_13.
  - Goal_apply proof_of_separate_pair_entail_wit_18_split_goal_14.
Qed.

Lemma proof_of_separate_pair_entail_wit_19_split_goal_1 : separate_pair_entail_wit_19_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i=count_x) by lia. subst i.
  rewrite PreH45. rewrite !Zsublist_nil by lia. reflexivity.
Qed.

Lemma proof_of_separate_pair_entail_wit_19_split_goal_2 : separate_pair_entail_wit_19_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i=count_x) by lia. subst i.
  assert (Zlength (Znth y (BallStacks b0 h0) (@nil Z)) = m) as Hys.
  { unfold BallSelection in PreH17. tauto. }
  rewrite PreH44.
  rewrite (sublist_self (sublist (m-count_x) m (Znth y (BallStacks b0 h0) (@nil Z))) count_x)
    by (rewrite Zlength_sublist by lia; lia).
  rewrite <- (sublist_split 0 m (m-count_x)) by lia.
  apply sublist_self. lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_19_split_goal_3 : separate_pair_entail_wit_19_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Zlength (BallMarkedPart (Znth x (BallStacks b0 h0) (@nil Z)) mx 0 m 1) = count_x) as Hmarked.
  { unfold BallSelection in PreH17. tauto. }
  rewrite sublist_self by lia. exact PreH43.
Qed.

Lemma proof_of_separate_pair_entail_wit_19_split_goal_4 : separate_pair_entail_wit_19_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (k0+2*m+2*count_x+0) with k by lia. exact PreH37.
Qed.

Lemma proof_of_separate_pair_entail_wit_19_split_goal_5 : separate_pair_entail_wit_19_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (k0+2*m+2*count_x+0) with k by lia. exact PreH36.
Qed.

Lemma proof_of_separate_pair_entail_wit_19 : separate_pair_entail_wit_19.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_separate_pair_entail_wit_19_split_goal_1.
  - Goal_apply proof_of_separate_pair_entail_wit_19_split_goal_2.
  - Goal_apply proof_of_separate_pair_entail_wit_19_split_goal_3.
  - Goal_apply proof_of_separate_pair_entail_wit_19_split_goal_4.
  - Goal_apply proof_of_separate_pair_entail_wit_19_split_goal_5.
Qed.

Lemma proof_of_separate_pair_entail_wit_20_split_goal_1 : separate_pair_entail_wit_20_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || auto).
  assert (Lq : Zlength (BallMarkedPart (Znth x (BallStacks b0 h0) (@nil Z)) mx 0 m 1) = count_x)
    by (unfold BallSelection in PreH27; tauto).
  pose proof (ball_empty_marked_step__pair_empty_x m x y e
    (BallStacks b h) (BallStacks b1 h1)
    (BallMarkedPart (Znth x (BallStacks b0 h0) (@nil Z)) mx 0 m 0)
    (BallMarkedPart (Znth x (BallStacks b0 h0) (@nil Z)) mx 0 m 1)
    (Znth y (BallStacks b0 h0) (@nil Z)) count_x i
    (ball_stack_count__pair_empty_x b h PreH33)
    ltac:(lia) ltac:(lia) ltac:(lia) PreH22 PreH23 PreH24 Lq
    ltac:(lia) PreH53 PreH54 PreH55 PreH3) as HH. tauto.
Qed.

Lemma proof_of_separate_pair_entail_wit_20_split_goal_2 : separate_pair_entail_wit_20_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || auto).
  assert (Lq : Zlength (BallMarkedPart (Znth x (BallStacks b0 h0) (@nil Z)) mx 0 m 1) = count_x)
    by (unfold BallSelection in PreH27; tauto).
  pose proof (ball_empty_marked_step__pair_empty_x m x y e
    (BallStacks b h) (BallStacks b1 h1)
    (BallMarkedPart (Znth x (BallStacks b0 h0) (@nil Z)) mx 0 m 0)
    (BallMarkedPart (Znth x (BallStacks b0 h0) (@nil Z)) mx 0 m 1)
    (Znth y (BallStacks b0 h0) (@nil Z)) count_x i
    (ball_stack_count__pair_empty_x b h PreH33)
    ltac:(lia) ltac:(lia) ltac:(lia) PreH22 PreH23 PreH24 Lq
    ltac:(lia) PreH53 PreH54 PreH55 PreH3) as HH. tauto.
Qed.

Lemma proof_of_separate_pair_entail_wit_20_split_goal_3 : separate_pair_entail_wit_20_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || auto).
  assert (Lq : Zlength (BallMarkedPart (Znth x (BallStacks b0 h0) (@nil Z)) mx 0 m 1) = count_x)
    by (unfold BallSelection in PreH27; tauto).
  pose proof (ball_empty_marked_step__pair_empty_x m x y e
    (BallStacks b h) (BallStacks b1 h1)
    (BallMarkedPart (Znth x (BallStacks b0 h0) (@nil Z)) mx 0 m 0)
    (BallMarkedPart (Znth x (BallStacks b0 h0) (@nil Z)) mx 0 m 1)
    (Znth y (BallStacks b0 h0) (@nil Z)) count_x i
    (ball_stack_count__pair_empty_x b h PreH33)
    ltac:(lia) ltac:(lia) ltac:(lia) PreH22 PreH23 PreH24 Lq
    ltac:(lia) PreH53 PreH54 PreH55 PreH3) as HH. tauto.
Qed.

Lemma proof_of_separate_pair_entail_wit_20_split_goal_4 : separate_pair_entail_wit_20_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || auto).
  transitivity (sublist 0 k0 log); [|exact PreH49].
  eapply (ball_prefix_transport__pair_empty_x log1 log k0 k); [lia|exact PreH4].
Qed.

Lemma proof_of_separate_pair_entail_wit_20_split_goal_5 : separate_pair_entail_wit_20_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || auto).
  eapply (ball_step_frame__pair_empty_x m x y e
    (BallStacks b h) (BallStacks b1 h1) (BallStacks b0 h0));
    try eassumption; try lia. apply ball_stack_count__pair_empty_x. exact PreH33.
Qed.

Lemma proof_of_separate_pair_entail_wit_20_split_goal_6 : separate_pair_entail_wit_20_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || auto).
  replace (k0+2*m+2*count_x+(i+1)) with (k+1) by lia.
  eapply (ball_log_extend__pair_empty_x x y e log log1 k0 k);
    try eassumption; lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_20_split_goal_7 : separate_pair_entail_wit_20_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || auto).
  replace (k0+2*m+2*count_x+(i+1)) with (k+1) by lia.
  eapply (ball_run_extend__pair_empty_x 50 m (BallStacks b0 h0)
    (BallStacks b h) (BallStacks b1 h1) log log1 k0 k
    (cons x (cons e (@nil Z)))); try eassumption; lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_20_split_goal_8 : separate_pair_entail_wit_20_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || auto).
  eapply (ball_height_frame__pair_empty_x x y e h h1 h0);
    try eassumption; try lia. unfold BallStorage in PreH33. tauto.
Qed.

Lemma proof_of_separate_pair_entail_wit_20_split_goal_9 : separate_pair_entail_wit_20_split_goal_9.
Proof.
  LLM_pre_process ltac:(lia || auto).
  pose proof (ball_move_heights__pair_empty_x m x y e b h h1
    (BallStacks b1 h1) PreH33 ltac:(lia) ltac:(lia) ltac:(lia)
    PreH22 PreH23 PreH24 PreH13 ltac:(lia) ltac:(lia) ltac:(lia)
    PreH3 PreH2) as HH. lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_20_split_goal_10 : separate_pair_entail_wit_20_split_goal_10.
Proof.
  LLM_pre_process ltac:(lia || auto).
  pose proof (ball_move_heights__pair_empty_x m x y e b h h1
    (BallStacks b1 h1) PreH33 ltac:(lia) ltac:(lia) ltac:(lia)
    PreH22 PreH23 PreH24 PreH13 ltac:(lia) ltac:(lia) ltac:(lia)
    PreH3 PreH2) as HH. lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_20_split_goal_11 : separate_pair_entail_wit_20_split_goal_11.
Proof.
  LLM_pre_process ltac:(lia || auto).
  pose proof (ball_move_heights__pair_empty_x m x y e b h h1
    (BallStacks b1 h1) PreH33 ltac:(lia) ltac:(lia) ltac:(lia)
    PreH22 PreH23 PreH24 PreH13 ltac:(lia) ltac:(lia) ltac:(lia)
    PreH3 PreH2) as HH. lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_20_split_goal_12 : separate_pair_entail_wit_20_split_goal_12.
Proof.
  LLM_pre_process ltac:(lia || auto).
  pose proof (ball_move_heights__pair_empty_x m x y e b h h1
    (BallStacks b1 h1) PreH33 ltac:(lia) ltac:(lia) ltac:(lia)
    PreH22 PreH23 PreH24 PreH13 ltac:(lia) ltac:(lia) ltac:(lia)
    PreH3 PreH2) as HH. lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_20_split_goal_13 : separate_pair_entail_wit_20_split_goal_13.
Proof.
  LLM_pre_process ltac:(lia || auto).
  pose proof (ball_move_heights__pair_empty_x m x y e b h h1
    (BallStacks b1 h1) PreH33 ltac:(lia) ltac:(lia) ltac:(lia)
    PreH22 PreH23 PreH24 PreH13 ltac:(lia) ltac:(lia) ltac:(lia)
    PreH3 PreH2) as HH. lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_20_split_goal_14 : separate_pair_entail_wit_20_split_goal_14.
Proof.
  LLM_pre_process ltac:(lia || auto).
  pose proof (ball_move_heights__pair_empty_x m x y e b h h1
    (BallStacks b1 h1) PreH33 ltac:(lia) ltac:(lia) ltac:(lia)
    PreH22 PreH23 PreH24 PreH13 ltac:(lia) ltac:(lia) ltac:(lia)
    PreH3 PreH2) as HH. lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_20 : separate_pair_entail_wit_20.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_separate_pair_entail_wit_20_split_goal_1.
  - Goal_apply proof_of_separate_pair_entail_wit_20_split_goal_2.
  - Goal_apply proof_of_separate_pair_entail_wit_20_split_goal_3.
  - Goal_apply proof_of_separate_pair_entail_wit_20_split_goal_4.
  - Goal_apply proof_of_separate_pair_entail_wit_20_split_goal_5.
  - Goal_apply proof_of_separate_pair_entail_wit_20_split_goal_6.
  - Goal_apply proof_of_separate_pair_entail_wit_20_split_goal_7.
  - Goal_apply proof_of_separate_pair_entail_wit_20_split_goal_8.
  - Goal_apply proof_of_separate_pair_entail_wit_20_split_goal_9.
  - Goal_apply proof_of_separate_pair_entail_wit_20_split_goal_10.
  - Goal_apply proof_of_separate_pair_entail_wit_20_split_goal_11.
  - Goal_apply proof_of_separate_pair_entail_wit_20_split_goal_12.
  - Goal_apply proof_of_separate_pair_entail_wit_20_split_goal_13.
  - Goal_apply proof_of_separate_pair_entail_wit_20_split_goal_14.
Qed.

Lemma proof_of_separate_pair_entail_wit_21_split_goal_1 : separate_pair_entail_wit_21_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || auto).
  replace (m - 1 + 1) with m by lia.
  rewrite ball_mark_empty__pair_empty_x. simpl. rewrite app_nil_r.
  replace (count_x - i) with 0 in PreH45 by lia.
  rewrite (sublist_self _ count_x) in PreH45.
  - exact PreH45.
  - unfold BallSelection in PreH17. intuition lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_21_split_goal_2 : separate_pair_entail_wit_21_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || auto).
  replace (m - 1 + 1) with m by lia.
  rewrite sublist_self; [exact PreH44 |].
  unfold BallSelection in PreH17. intuition lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_21_split_goal_3 : separate_pair_entail_wit_21_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || auto).
  replace (m - 1 + 1) with m by lia.
  rewrite ball_mark_empty__pair_empty_x. simpl. rewrite app_nil_r.
  replace (count_x - i) with 0 in PreH43 by lia.
  rewrite Zsublist_nil, app_nil_r in PreH43 by lia. exact PreH43.
Qed.

Lemma proof_of_separate_pair_entail_wit_21_split_goal_4 : separate_pair_entail_wit_21_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || auto).
  replace (k0 + 2*m + 3*count_x + m - 1 - (m - 1)) with k by lia.
  exact PreH37.
Qed.

Lemma proof_of_separate_pair_entail_wit_21_split_goal_5 : separate_pair_entail_wit_21_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || auto).
  replace (k0 + 2*m + 3*count_x + m - 1 - (m - 1)) with k by lia.
  exact PreH36.
Qed.

Lemma proof_of_separate_pair_entail_wit_21 : separate_pair_entail_wit_21.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_separate_pair_entail_wit_21_split_goal_1.
  - Goal_apply proof_of_separate_pair_entail_wit_21_split_goal_2.
  - Goal_apply proof_of_separate_pair_entail_wit_21_split_goal_3.
  - Goal_apply proof_of_separate_pair_entail_wit_21_split_goal_4.
  - Goal_apply proof_of_separate_pair_entail_wit_21_split_goal_5.
Qed.

Lemma proof_of_separate_pair_entail_wit_22_1_split_goal_1 : separate_pair_entail_wit_22_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hlen: Zlength (BallStacks b h) = 52) by
    (apply ball_stacks_length__pair_route_y; exact PreH33).
  destruct (ball_step_at__pair_route_y 50 m y e
    (BallStacks b h) (BallStacks b1 h1) Hlen ltac:(lia) ltac:(lia) ltac:(lia) PreH3)
    as [Hsrc [Hdst Hother]].
  assert (Hys: Zlength (Znth y (BallStacks b0 h0) (@nil Z)) = m) by
    (unfold BallSelection in PreH27; tauto).
  destruct (ball_pop_prefix__pair_route_y (Znth y (BallStacks b0 h0) (@nil Z)) i m Hys ltac:(lia))
    as [Hpop Htop].
  rewrite PreH54 in Hsrc,Hdst. rewrite Hpop in Hsrc. rewrite Htop in Hdst.
  replace (i-1+1) with i by lia.
  destruct (ball_marked_revs__pair_route_y middle side m
    (Znth x (BallStacks b0 h0) (@nil Z)) (Znth y (BallStacks b0 h0) (@nil Z))
    mx my count_x i PreH27 ltac:(lia) ltac:(lia)) as [Hyes Hno].
  destruct (Hyes PreH60) as [Hmarked Hunmarked].
  rewrite Hdst, PreH55, Hmarked. now rewrite app_assoc.
Qed.

Lemma proof_of_separate_pair_entail_wit_22_1_split_goal_2 : separate_pair_entail_wit_22_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hlen: Zlength (BallStacks b h) = 52) by
    (apply ball_stacks_length__pair_route_y; exact PreH33).
  destruct (ball_step_at__pair_route_y 50 m y e
    (BallStacks b h) (BallStacks b1 h1) Hlen ltac:(lia) ltac:(lia) ltac:(lia) PreH3)
    as [Hsrc [Hdst Hother]].
  assert (Hys: Zlength (Znth y (BallStacks b0 h0) (@nil Z)) = m) by
    (unfold BallSelection in PreH27; tauto).
  destruct (ball_pop_prefix__pair_route_y (Znth y (BallStacks b0 h0) (@nil Z)) i m Hys ltac:(lia))
    as [Hpop Htop].
  rewrite PreH54 in Hsrc,Hdst. rewrite Hpop in Hsrc. rewrite Htop in Hdst.
  replace (i-1+1) with i by lia.
  exact Hsrc.
Qed.

Lemma proof_of_separate_pair_entail_wit_22_1_split_goal_3 : separate_pair_entail_wit_22_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hlen: Zlength (BallStacks b h) = 52) by
    (apply ball_stacks_length__pair_route_y; exact PreH33).
  destruct (ball_step_at__pair_route_y 50 m y e
    (BallStacks b h) (BallStacks b1 h1) Hlen ltac:(lia) ltac:(lia) ltac:(lia) PreH3)
    as [Hsrc [Hdst Hother]].
  assert (Hys: Zlength (Znth y (BallStacks b0 h0) (@nil Z)) = m) by
    (unfold BallSelection in PreH27; tauto).
  destruct (ball_pop_prefix__pair_route_y (Znth y (BallStacks b0 h0) (@nil Z)) i m Hys ltac:(lia))
    as [Hpop Htop].
  rewrite PreH54 in Hsrc,Hdst. rewrite Hpop in Hsrc. rewrite Htop in Hdst.
  replace (i-1+1) with i by lia.
  destruct (ball_marked_revs__pair_route_y middle side m
    (Znth x (BallStacks b0 h0) (@nil Z)) (Znth y (BallStacks b0 h0) (@nil Z))
    mx my count_x i PreH27 ltac:(lia) ltac:(lia)) as [Hyes Hno].
  destruct (Hyes PreH60) as [Hmarked Hunmarked].
  rewrite Hother by lia. rewrite PreH53,Hunmarked. reflexivity.
Qed.

Lemma proof_of_separate_pair_entail_wit_22_1_split_goal_4 : separate_pair_entail_wit_22_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  transitivity (sublist 0 k0 log).
  - eapply ball_prefix_restrict__pair_route_y with (k:=k); [lia|exact PreH4].
  - exact PreH49.
Qed.

Lemma proof_of_separate_pair_entail_wit_22_1_split_goal_5 : separate_pair_entail_wit_22_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia).
  eapply ball_frame_trans__pair_route_y; [exact PreH48|].
  eapply ball_step_frame__pair_route_y with (a:=y) (d:=e) (n:=50) (m:=m); [lia|lia| | |exact PreH3]; simpl; auto.
Qed.

Lemma proof_of_separate_pair_entail_wit_22_1_split_goal_6 : separate_pair_entail_wit_22_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia).
  replace (k0+2*m+3*count_x+m-1-(i-1)) with (k+1) by lia.
  eapply ball_log_extend__pair_route_y; try eassumption; try lia; simpl; auto.
Qed.

Lemma proof_of_separate_pair_entail_wit_22_1_split_goal_7 : separate_pair_entail_wit_22_1_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia).
  replace (k0+2*m+3*count_x+m-1-(i-1)) with (k+1) by lia.
  eapply ball_run_extend__pair_route_y; try eassumption; try lia; simpl; auto.
Qed.

Lemma proof_of_separate_pair_entail_wit_22_1_split_goal_8 : separate_pair_entail_wit_22_1_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia).
  eapply ball_height_frame__pair_route_y with (a:=y) (d:=e) (h:=h); try eassumption; try lia; simpl; auto.
Qed.

Lemma proof_of_separate_pair_entail_wit_22_1_split_goal_9 : separate_pair_entail_wit_22_1_split_goal_9.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (ball_height_bounds__pair_route_y b h b1 h1 y e m
    PreH33 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH2 PreH3)
    as [Hsource [Hdest Hother]].
  lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_22_1_split_goal_10 : separate_pair_entail_wit_22_1_split_goal_10.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (ball_height_bounds__pair_route_y b h b1 h1 y e m
    PreH33 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH2 PreH3)
    as [Hsource [Hdest Hother]].
  lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_22_1_split_goal_11 : separate_pair_entail_wit_22_1_split_goal_11.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (ball_height_bounds__pair_route_y b h b1 h1 y e m
    PreH33 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH2 PreH3)
    as [Hsource [Hdest Hother]].
  lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_22_1_split_goal_12 : separate_pair_entail_wit_22_1_split_goal_12.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (ball_height_bounds__pair_route_y b h b1 h1 y e m
    PreH33 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH2 PreH3)
    as [Hsource [Hdest Hother]].
  lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_22_1_split_goal_13 : separate_pair_entail_wit_22_1_split_goal_13.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (ball_height_bounds__pair_route_y b h b1 h1 y e m
    PreH33 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH2 PreH3)
    as [Hsource [Hdest Hother]].
  rewrite Hother by lia. lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_22_1_split_goal_14 : separate_pair_entail_wit_22_1_split_goal_14.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (ball_height_bounds__pair_route_y b h b1 h1 y e m
    PreH33 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH2 PreH3)
    as [Hsource [Hdest Hother]].
  rewrite Hother by lia. lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_22_1 : separate_pair_entail_wit_22_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_separate_pair_entail_wit_22_1_split_goal_1.
  - Goal_apply proof_of_separate_pair_entail_wit_22_1_split_goal_2.
  - Goal_apply proof_of_separate_pair_entail_wit_22_1_split_goal_3.
  - Goal_apply proof_of_separate_pair_entail_wit_22_1_split_goal_4.
  - Goal_apply proof_of_separate_pair_entail_wit_22_1_split_goal_5.
  - Goal_apply proof_of_separate_pair_entail_wit_22_1_split_goal_6.
  - Goal_apply proof_of_separate_pair_entail_wit_22_1_split_goal_7.
  - Goal_apply proof_of_separate_pair_entail_wit_22_1_split_goal_8.
  - Goal_apply proof_of_separate_pair_entail_wit_22_1_split_goal_9.
  - Goal_apply proof_of_separate_pair_entail_wit_22_1_split_goal_10.
  - Goal_apply proof_of_separate_pair_entail_wit_22_1_split_goal_11.
  - Goal_apply proof_of_separate_pair_entail_wit_22_1_split_goal_12.
  - Goal_apply proof_of_separate_pair_entail_wit_22_1_split_goal_13.
  - Goal_apply proof_of_separate_pair_entail_wit_22_1_split_goal_14.
Qed.

Lemma proof_of_separate_pair_entail_wit_22_2_split_goal_1 : separate_pair_entail_wit_22_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hlen: Zlength (BallStacks b h) = 52) by
    (apply ball_stacks_length__pair_route_y; exact PreH33).
  destruct (ball_step_at__pair_route_y 50 m y x
    (BallStacks b h) (BallStacks b1 h1) Hlen ltac:(lia) ltac:(lia) ltac:(lia) PreH3)
    as [Hsrc [Hdst Hother]].
  assert (Hys: Zlength (Znth y (BallStacks b0 h0) (@nil Z)) = m) by
    (unfold BallSelection in PreH27; tauto).
  destruct (ball_pop_prefix__pair_route_y (Znth y (BallStacks b0 h0) (@nil Z)) i m Hys ltac:(lia))
    as [Hpop Htop].
  rewrite PreH54 in Hsrc,Hdst. rewrite Hpop in Hsrc. rewrite Htop in Hdst.
  replace (i-1+1) with i by lia.
  destruct (ball_marked_revs__pair_route_y middle side m
    (Znth x (BallStacks b0 h0) (@nil Z)) (Znth y (BallStacks b0 h0) (@nil Z))
    mx my count_x i PreH27 ltac:(lia) ltac:(lia)) as [Hyes Hno].
  destruct (Hno PreH60) as [Hmarked Hunmarked].
  rewrite Hother by lia. rewrite PreH55,Hunmarked. reflexivity.
Qed.

Lemma proof_of_separate_pair_entail_wit_22_2_split_goal_2 : separate_pair_entail_wit_22_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hlen: Zlength (BallStacks b h) = 52) by
    (apply ball_stacks_length__pair_route_y; exact PreH33).
  destruct (ball_step_at__pair_route_y 50 m y x
    (BallStacks b h) (BallStacks b1 h1) Hlen ltac:(lia) ltac:(lia) ltac:(lia) PreH3)
    as [Hsrc [Hdst Hother]].
  assert (Hys: Zlength (Znth y (BallStacks b0 h0) (@nil Z)) = m) by
    (unfold BallSelection in PreH27; tauto).
  destruct (ball_pop_prefix__pair_route_y (Znth y (BallStacks b0 h0) (@nil Z)) i m Hys ltac:(lia))
    as [Hpop Htop].
  rewrite PreH54 in Hsrc,Hdst. rewrite Hpop in Hsrc. rewrite Htop in Hdst.
  replace (i-1+1) with i by lia.
  exact Hsrc.
Qed.

Lemma proof_of_separate_pair_entail_wit_22_2_split_goal_3 : separate_pair_entail_wit_22_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hlen: Zlength (BallStacks b h) = 52) by
    (apply ball_stacks_length__pair_route_y; exact PreH33).
  destruct (ball_step_at__pair_route_y 50 m y x
    (BallStacks b h) (BallStacks b1 h1) Hlen ltac:(lia) ltac:(lia) ltac:(lia) PreH3)
    as [Hsrc [Hdst Hother]].
  assert (Hys: Zlength (Znth y (BallStacks b0 h0) (@nil Z)) = m) by
    (unfold BallSelection in PreH27; tauto).
  destruct (ball_pop_prefix__pair_route_y (Znth y (BallStacks b0 h0) (@nil Z)) i m Hys ltac:(lia))
    as [Hpop Htop].
  rewrite PreH54 in Hsrc,Hdst. rewrite Hpop in Hsrc. rewrite Htop in Hdst.
  replace (i-1+1) with i by lia.
  destruct (ball_marked_revs__pair_route_y middle side m
    (Znth x (BallStacks b0 h0) (@nil Z)) (Znth y (BallStacks b0 h0) (@nil Z))
    mx my count_x i PreH27 ltac:(lia) ltac:(lia)) as [Hyes Hno].
  destruct (Hno PreH60) as [Hmarked Hunmarked].
  rewrite Hdst,PreH53,Hmarked. now rewrite app_assoc.
Qed.

Lemma proof_of_separate_pair_entail_wit_22_2_split_goal_4 : separate_pair_entail_wit_22_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  transitivity (sublist 0 k0 log).
  - eapply ball_prefix_restrict__pair_route_y with (k:=k); [lia|exact PreH4].
  - exact PreH49.
Qed.

Lemma proof_of_separate_pair_entail_wit_22_2_split_goal_5 : separate_pair_entail_wit_22_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia).
  eapply ball_frame_trans__pair_route_y; [exact PreH48|].
  eapply ball_step_frame__pair_route_y with (a:=y) (d:=x) (n:=50) (m:=m); [lia|lia| | |exact PreH3]; simpl; auto.
Qed.

Lemma proof_of_separate_pair_entail_wit_22_2_split_goal_6 : separate_pair_entail_wit_22_2_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia).
  replace (k0+2*m+3*count_x+m-1-(i-1)) with (k+1) by lia.
  eapply ball_log_extend__pair_route_y; try eassumption; try lia; simpl; auto.
Qed.

Lemma proof_of_separate_pair_entail_wit_22_2_split_goal_7 : separate_pair_entail_wit_22_2_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia).
  replace (k0+2*m+3*count_x+m-1-(i-1)) with (k+1) by lia.
  eapply ball_run_extend__pair_route_y; try eassumption; try lia; simpl; auto.
Qed.

Lemma proof_of_separate_pair_entail_wit_22_2_split_goal_8 : separate_pair_entail_wit_22_2_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia).
  eapply ball_height_frame__pair_route_y with (a:=y) (d:=x) (h:=h); try eassumption; try lia; simpl; auto.
Qed.

Lemma proof_of_separate_pair_entail_wit_22_2_split_goal_9 : separate_pair_entail_wit_22_2_split_goal_9.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (ball_height_bounds__pair_route_y b h b1 h1 y x m
    PreH33 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH2 PreH3)
    as [Hsource [Hdest Hother]].
  rewrite Hother by lia. lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_22_2_split_goal_10 : separate_pair_entail_wit_22_2_split_goal_10.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (ball_height_bounds__pair_route_y b h b1 h1 y x m
    PreH33 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH2 PreH3)
    as [Hsource [Hdest Hother]].
  rewrite Hother by lia. lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_22_2_split_goal_11 : separate_pair_entail_wit_22_2_split_goal_11.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (ball_height_bounds__pair_route_y b h b1 h1 y x m
    PreH33 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH2 PreH3)
    as [Hsource [Hdest Hother]].
  lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_22_2_split_goal_12 : separate_pair_entail_wit_22_2_split_goal_12.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (ball_height_bounds__pair_route_y b h b1 h1 y x m
    PreH33 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH2 PreH3)
    as [Hsource [Hdest Hother]].
  lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_22_2_split_goal_13 : separate_pair_entail_wit_22_2_split_goal_13.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (ball_height_bounds__pair_route_y b h b1 h1 y x m
    PreH33 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH2 PreH3)
    as [Hsource [Hdest Hother]].
  lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_22_2_split_goal_14 : separate_pair_entail_wit_22_2_split_goal_14.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (ball_height_bounds__pair_route_y b h b1 h1 y x m
    PreH33 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH2 PreH3)
    as [Hsource [Hdest Hother]].
  lia.
Qed.

Lemma proof_of_separate_pair_entail_wit_22_2 : separate_pair_entail_wit_22_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_separate_pair_entail_wit_22_2_split_goal_1.
  - Goal_apply proof_of_separate_pair_entail_wit_22_2_split_goal_2.
  - Goal_apply proof_of_separate_pair_entail_wit_22_2_split_goal_3.
  - Goal_apply proof_of_separate_pair_entail_wit_22_2_split_goal_4.
  - Goal_apply proof_of_separate_pair_entail_wit_22_2_split_goal_5.
  - Goal_apply proof_of_separate_pair_entail_wit_22_2_split_goal_6.
  - Goal_apply proof_of_separate_pair_entail_wit_22_2_split_goal_7.
  - Goal_apply proof_of_separate_pair_entail_wit_22_2_split_goal_8.
  - Goal_apply proof_of_separate_pair_entail_wit_22_2_split_goal_9.
  - Goal_apply proof_of_separate_pair_entail_wit_22_2_split_goal_10.
  - Goal_apply proof_of_separate_pair_entail_wit_22_2_split_goal_11.
  - Goal_apply proof_of_separate_pair_entail_wit_22_2_split_goal_12.
  - Goal_apply proof_of_separate_pair_entail_wit_22_2_split_goal_13.
  - Goal_apply proof_of_separate_pair_entail_wit_22_2_split_goal_14.
Qed.

Lemma proof_of_separate_pair_return_wit_1 : separate_pair_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = -1) as Hi by lia. subst i.
  replace (-1 + 1) with 0 in * by lia.
  assert (Znth y (BallStacks b h) (@nil Z) = @nil Z) as Hyfinal.
  { rewrite PreH44. apply Zsublist_nil. lia. }
  assert (h = replace_Znth e m (replace_Znth y 0 h0) /\
    Znth x h 0 = m /\ Znth y h 0 = 0 /\ Znth e h 0 = m /\
    BallSide middle side (Znth e (BallStacks b h) (@nil Z))) as Hresult.
  { eapply (ball_pair_finished__pair_result b0 h0 b h x y e m
      middle side mx my count_x); eauto; lia. }
  destruct Hresult as [Hheight [Hfx [Hfy [Hfe Hside]]]].
  destruct PreH17 as [[Hside0 | Hside1] Hrest].
  - subst side. Left. Exists b h log k 0.
    split_pure_spatial.
    + cancel (IntArray.full ( &( "height" ) ) 52 h). cancel.
    + split_pures; dump_pre_spatial; auto.
  - subst side. Right. Exists b h log k 1.
    split_pure_spatial.
    + cancel (IntArray.full ( &( "height" ) ) 52 h). cancel.
    + split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_separate_pair_partial_solve_wit_14_pure_split_goal_1 : separate_pair_partial_solve_wit_14_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  assert (Znth y h 0 = m-i /\ Znth e h 0 = i) as Hstage.
  { eapply (ball_stage_heights__pair_shift_y m i y e b h
      (Znth y (BallStacks b0 h0) (@nil Z))); try eassumption; try lia.
    match goal with H : BallSelection ?mid ?side ?m ?xs ?ys ?mx ?my ?k |- _ =>
      pose proof (ball_selection_lengths__pair_shift_y mid side m xs ys mx my k H) as Hlengths
    end. tauto. }
  destruct Hstage. lia.
Qed.

Lemma proof_of_separate_pair_partial_solve_wit_14_pure_split_goal_2 : separate_pair_partial_solve_wit_14_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  assert (Znth y h 0 = m-i /\ Znth e h 0 = i) as Hstage.
  { eapply (ball_stage_heights__pair_shift_y m i y e b h
      (Znth y (BallStacks b0 h0) (@nil Z))); try eassumption; try lia.
    match goal with H : BallSelection ?mid ?side ?m ?xs ?ys ?mx ?my ?k |- _ =>
      pose proof (ball_selection_lengths__pair_shift_y mid side m xs ys mx my k H) as Hlengths
    end. tauto. }
  destruct Hstage. lia.
Qed.

Lemma proof_of_separate_pair_partial_solve_wit_14_pure : separate_pair_partial_solve_wit_14_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_separate_pair_partial_solve_wit_14_pure_split_goal_1.
  - Goal_apply proof_of_separate_pair_partial_solve_wit_14_pure_split_goal_2.
Qed.

Lemma proof_of_separate_pair_partial_solve_wit_16_pure_split_goal_1 : separate_pair_partial_solve_wit_16_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (ball_selection_marks__pair_route_x _ _ _ _ _ _ _ _ i PreH37 ltac:(lia) ltac:(lia)) as (Hxs & Hys & Hmx & Hmark).  pose proof (ball_stack_height__pair_route_x b h x PreH43 ltac:(lia) ltac:(lia)) as Hheight.
  rewrite PreH63,Zlength_sublist in Hheight by lia. lia.
Qed.

Lemma proof_of_separate_pair_partial_solve_wit_16_pure_split_goal_2 : separate_pair_partial_solve_wit_16_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (ball_selection_marks__pair_route_x _ _ _ _ _ _ _ _ i PreH37 ltac:(lia) ltac:(lia)) as (Hxs & Hys & Hmx & Hmark).  assert (Znth i mx 0 = 1) as Hbit by (destruct Hmark; lia).
  assert (Zlength (BallMarkedPart (Znth x (BallStacks b0 h0) nil) mx 0 m 1) = count_x) as Hcount by (unfold BallSelection in PreH37; tauto).
  pose proof (ball_marked_suffix_bound__pair_route_x (Znth x (BallStacks b0 h0) nil) mx i m 1 count_x ltac:(lia) ltac:(lia) ltac:(lia) Hbit Hcount) as Hroom.
  pose proof (ball_stack_height__pair_route_x b h y PreH43 ltac:(lia) ltac:(lia)) as Hheight.
  rewrite PreH64,Zlength_app,!ball_rev_length__pair_route_x in Hheight.
  rewrite Zlength_sublist in Hheight by lia. lia.
Qed.

Lemma proof_of_separate_pair_partial_solve_wit_16_pure : separate_pair_partial_solve_wit_16_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_separate_pair_partial_solve_wit_16_pure_split_goal_1.
  - Goal_apply proof_of_separate_pair_partial_solve_wit_16_pure_split_goal_2.
Qed.

Lemma proof_of_separate_pair_partial_solve_wit_17_pure_split_goal_1 : separate_pair_partial_solve_wit_17_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (ball_selection_marks__pair_route_x _ _ _ _ _ _ _ _ i PreH37 ltac:(lia) ltac:(lia)) as (Hxs & Hys & Hmx & Hmark).  pose proof (ball_stack_height__pair_route_x b h x PreH43 ltac:(lia) ltac:(lia)) as Hheight.
  rewrite PreH63,Zlength_sublist in Hheight by lia. lia.
Qed.

Lemma proof_of_separate_pair_partial_solve_wit_17_pure_split_goal_2 : separate_pair_partial_solve_wit_17_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (ball_selection_marks__pair_route_x _ _ _ _ _ _ _ _ i PreH37 ltac:(lia) ltac:(lia)) as (Hxs & Hys & Hmx & Hmark).  assert (Znth i mx 0 = 0) as Hbit by (destruct Hmark; lia).
  assert (Zlength (BallMarkedPart (Znth x (BallStacks b0 h0) nil) mx 0 m 0) = (m-count_x)) as Hcount by (unfold BallSelection in PreH37; tauto).
  pose proof (ball_marked_suffix_bound__pair_route_x (Znth x (BallStacks b0 h0) nil) mx i m 0 (m-count_x) ltac:(lia) ltac:(lia) ltac:(lia) Hbit Hcount) as Hroom.
  pose proof (ball_stack_height__pair_route_x b h e PreH43 ltac:(lia) ltac:(lia)) as Hheight.
  rewrite PreH65,Zlength_app,!ball_rev_length__pair_route_x in Hheight.
  rewrite Zlength_sublist in Hheight by lia. lia.
Qed.

Lemma proof_of_separate_pair_partial_solve_wit_17_pure : separate_pair_partial_solve_wit_17_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_separate_pair_partial_solve_wit_17_pure_split_goal_1.
  - Goal_apply proof_of_separate_pair_partial_solve_wit_17_pure_split_goal_2.
Qed.

Lemma proof_of_separate_pair_partial_solve_wit_18_pure_split_goal_1 : separate_pair_partial_solve_wit_18_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof PreH37 as SEL. unfold BallSelection in SEL.
  assert (LA : Zlength (BallMarkedPart (Znth x (BallStacks b0 h0) (@nil Z)) mx 0 m 0) = m-count_x) by tauto.
  pose proof (ball_call_heights__pair_restore_unmarked b h x e
    (BallMarkedPart (Znth x (BallStacks b0 h0) (@nil Z)) mx 0 m 0)
    (rev (sublist (m-count_x) m (Znth y (BallStacks b0 h0) (@nil Z))))
    i (m-count_x) m PreH43 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    PreH23 LA ltac:(lia) ltac:(lia) PreH63 PreH65) as CALL.
  tauto.
Qed.

Lemma proof_of_separate_pair_partial_solve_wit_18_pure_split_goal_2 : separate_pair_partial_solve_wit_18_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof PreH37 as SEL. unfold BallSelection in SEL.
  assert (LA : Zlength (BallMarkedPart (Znth x (BallStacks b0 h0) (@nil Z)) mx 0 m 0) = m-count_x) by tauto.
  pose proof (ball_call_heights__pair_restore_unmarked b h x e
    (BallMarkedPart (Znth x (BallStacks b0 h0) (@nil Z)) mx 0 m 0)
    (rev (sublist (m-count_x) m (Znth y (BallStacks b0 h0) (@nil Z))))
    i (m-count_x) m PreH43 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    PreH23 LA ltac:(lia) ltac:(lia) PreH63 PreH65) as CALL.
  tauto.
Qed.

Lemma proof_of_separate_pair_partial_solve_wit_18_pure : separate_pair_partial_solve_wit_18_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_separate_pair_partial_solve_wit_18_pure_split_goal_1.
  - Goal_apply proof_of_separate_pair_partial_solve_wit_18_pure_split_goal_2.
Qed.

Lemma proof_of_separate_pair_partial_solve_wit_19_pure_split_goal_1 : separate_pair_partial_solve_wit_19_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || auto).
  dump_pre_spatial.
  assert (Hheights : Znth x h 0 = m-count_x+i /\ Znth y h 0 = m-i).
  { eapply ball_restore_marked_heights__pair_restore_marked with
      (U:=BallMarkedPart (Znth x (BallStacks b0 h0) (@nil Z)) mx 0 m 0)
      (A:=BallMarkedPart (Znth x (BallStacks b0 h0) (@nil Z)) mx 0 m 1)
      (B:=Znth y (BallStacks b0 h0) (@nil Z));
      eauto; try lia; unfold BallSelection in PreH37; tauto. }
  lia.
Qed.

Lemma proof_of_separate_pair_partial_solve_wit_19_pure_split_goal_2 : separate_pair_partial_solve_wit_19_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || auto).
  dump_pre_spatial.
  assert (Hheights : Znth x h 0 = m-count_x+i /\ Znth y h 0 = m-i).
  { eapply ball_restore_marked_heights__pair_restore_marked with
      (U:=BallMarkedPart (Znth x (BallStacks b0 h0) (@nil Z)) mx 0 m 0)
      (A:=BallMarkedPart (Znth x (BallStacks b0 h0) (@nil Z)) mx 0 m 1)
      (B:=Znth y (BallStacks b0 h0) (@nil Z));
      eauto; try lia; unfold BallSelection in PreH37; tauto. }
  lia.
Qed.

Lemma proof_of_separate_pair_partial_solve_wit_19_pure : separate_pair_partial_solve_wit_19_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_separate_pair_partial_solve_wit_19_pure_split_goal_1.
  - Goal_apply proof_of_separate_pair_partial_solve_wit_19_pure_split_goal_2.
Qed.

Lemma proof_of_separate_pair_partial_solve_wit_20_pure_split_goal_1 : separate_pair_partial_solve_wit_20_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Zlength (Znth y (BallStacks b0 h0) (@nil Z)) = m) as Hys.
  { unfold BallSelection in PreH37. tauto. }
  pose proof (ball_stack_height__pair_restore_y b h e PreH43 ltac:(lia) ltac:(lia)) as Hheight.
  rewrite PreH65, ball_Zlength_rev__pair_restore_y in Hheight.
  rewrite !Zlength_sublist in Hheight by (rewrite ?Zlength_sublist by lia; lia).
  lia.
Qed.

Lemma proof_of_separate_pair_partial_solve_wit_20_pure_split_goal_2 : separate_pair_partial_solve_wit_20_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Zlength (Znth y (BallStacks b0 h0) (@nil Z)) = m) as Hys.
  { unfold BallSelection in PreH37. tauto. }
  pose proof (ball_stack_height__pair_restore_y b h y PreH43 ltac:(lia) ltac:(lia)) as Hheight.
  rewrite PreH64, Zlength_app in Hheight.
  rewrite !Zlength_sublist in Hheight by (rewrite ?Zlength_sublist by lia; lia).
  lia.
Qed.

Lemma proof_of_separate_pair_partial_solve_wit_20_pure : separate_pair_partial_solve_wit_20_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_separate_pair_partial_solve_wit_20_pure_split_goal_1.
  - Goal_apply proof_of_separate_pair_partial_solve_wit_20_pure_split_goal_2.
Qed.

Lemma proof_of_separate_pair_partial_solve_wit_21_pure_split_goal_1 : separate_pair_partial_solve_wit_21_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || auto).
  dump_pre_spatial.
  pose proof (ball_stack_height__pair_empty_x b h x PreH43 ltac:(lia) ltac:(lia)) as HL.
  rewrite PreH63, Zlength_app, Zlength_sublist in HL.
  - unfold BallSelection in PreH37. intuition lia.
  - unfold BallSelection in PreH37. intuition lia.
Qed.

Lemma proof_of_separate_pair_partial_solve_wit_21_pure_split_goal_2 : separate_pair_partial_solve_wit_21_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || auto).
  dump_pre_spatial.
  pose proof (ball_stack_height__pair_empty_x b h e PreH43 ltac:(lia) ltac:(lia)) as HL.
  rewrite PreH65, ball_len_rev__pair_empty_x, Zlength_sublist in HL.
  - lia.
  - unfold BallSelection in PreH37. intuition lia.
Qed.

Lemma proof_of_separate_pair_partial_solve_wit_21_pure : separate_pair_partial_solve_wit_21_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_separate_pair_partial_solve_wit_21_pure_split_goal_1.
  - Goal_apply proof_of_separate_pair_partial_solve_wit_21_pure_split_goal_2.
Qed.

Lemma proof_of_separate_pair_partial_solve_wit_23_pure_split_goal_1 : separate_pair_partial_solve_wit_23_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  assert (Hys: Zlength (Znth y (BallStacks b0 h0) (@nil Z)) = m) by
    (unfold BallSelection in PreH37; tauto).
  eapply ball_route_source__pair_route_y with
    (ys:=Znth y (BallStacks b0 h0) (@nil Z)) (i:=i) (m:=m); try eassumption; lia.
Qed.

Lemma proof_of_separate_pair_partial_solve_wit_23_pure_split_goal_2 : separate_pair_partial_solve_wit_23_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  pose proof (ball_stack_height__pair_route_y b h e PreH43 ltac:(lia) ltac:(lia)) as Hlen.
  rewrite PreH65 in Hlen.
  pose proof (proj1 (ball_route_room__pair_route_y middle side m
    (Znth x (BallStacks b0 h0) (@nil Z)) (Znth y (BallStacks b0 h0) (@nil Z))
    mx my count_x i PreH37 ltac:(lia) ltac:(lia)) PreH70) as Hroom.
  lia.
Qed.

Lemma proof_of_separate_pair_partial_solve_wit_23_pure : separate_pair_partial_solve_wit_23_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_separate_pair_partial_solve_wit_23_pure_split_goal_1.
  - Goal_apply proof_of_separate_pair_partial_solve_wit_23_pure_split_goal_2.
Qed.

Lemma proof_of_separate_pair_partial_solve_wit_24_pure_split_goal_1 : separate_pair_partial_solve_wit_24_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  assert (Hys: Zlength (Znth y (BallStacks b0 h0) (@nil Z)) = m) by
    (unfold BallSelection in PreH37; tauto).
  eapply ball_route_source__pair_route_y with
    (ys:=Znth y (BallStacks b0 h0) (@nil Z)) (i:=i) (m:=m); try eassumption; lia.
Qed.

Lemma proof_of_separate_pair_partial_solve_wit_24_pure_split_goal_2 : separate_pair_partial_solve_wit_24_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  pose proof (ball_stack_height__pair_route_y b h x PreH43 ltac:(lia) ltac:(lia)) as Hlen.
  rewrite PreH63 in Hlen.
  pose proof (proj2 (ball_route_room__pair_route_y middle side m
    (Znth x (BallStacks b0 h0) (@nil Z)) (Znth y (BallStacks b0 h0) (@nil Z))
    mx my count_x i PreH37 ltac:(lia) ltac:(lia)) PreH70) as Hroom.
  lia.
Qed.

Lemma proof_of_separate_pair_partial_solve_wit_24_pure : separate_pair_partial_solve_wit_24_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_separate_pair_partial_solve_wit_24_pure_split_goal_1.
  - Goal_apply proof_of_separate_pair_partial_solve_wit_24_pure_split_goal_2.
Qed.

Lemma proof_of_sort_colors_entail_wit_1_split_goal_1 : sort_colors_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (rewrite Zsublist_nil by lia; constructor).
Qed.

Lemma proof_of_sort_colors_entail_wit_1_split_goal_2 : sort_colors_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (rewrite Zsublist_nil by lia; unfold BallRun;
    exists (cons (BallStacks b0 h0) nil);
    repeat split; try reflexivity;
    intros j Hj; rewrite Zlength_nil in Hj; lia).
Qed.

Lemma proof_of_sort_colors_entail_wit_1_split_goal_3 : sort_colors_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (unfold BallFrame; intros; reflexivity).
Qed.

Lemma proof_of_sort_colors_entail_wit_1_split_goal_4 : sort_colors_entail_wit_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (rewrite <- PreH11;
    apply ball_partition_entry__sort_entry; [lia|exact PreH15]).
Qed.

Lemma proof_of_sort_colors_entail_wit_1_split_goal_5 : sort_colors_entail_wit_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (unfold BallFrame; intros; reflexivity).
Qed.

Lemma proof_of_sort_colors_entail_wit_1_split_goal_6 : sort_colors_entail_wit_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (reflexivity).
Qed.

Lemma proof_of_sort_colors_entail_wit_1_split_goal_7 : sort_colors_entail_wit_1_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (reflexivity).
Qed.

Lemma proof_of_sort_colors_entail_wit_1_split_goal_8 : sort_colors_entail_wit_1_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (specialize (PreH12 0 ltac:(lia)); lia).
Qed.

Lemma proof_of_sort_colors_entail_wit_1_split_goal_9 : sort_colors_entail_wit_1_split_goal_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (specialize (PreH12 0 ltac:(lia)); lia).
Qed.

Lemma proof_of_sort_colors_entail_wit_1_split_goal_10 : sort_colors_entail_wit_1_split_goal_10.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (pose proof (ball_midpoint__sort_entry low high ltac:(lia) ltac:(lia)); lia).
Qed.

Lemma proof_of_sort_colors_entail_wit_1_split_goal_11 : sort_colors_entail_wit_1_split_goal_11.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (pose proof (ball_midpoint__sort_entry low high ltac:(lia) ltac:(lia)); lia).
Qed.

Lemma proof_of_sort_colors_entail_wit_1 : sort_colors_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_colors_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_sort_colors_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_sort_colors_entail_wit_1_split_goal_3.
  - Goal_apply proof_of_sort_colors_entail_wit_1_split_goal_4.
  - Goal_apply proof_of_sort_colors_entail_wit_1_split_goal_5.
  - Goal_apply proof_of_sort_colors_entail_wit_1_split_goal_6.
  - Goal_apply proof_of_sort_colors_entail_wit_1_split_goal_7.
  - Goal_apply proof_of_sort_colors_entail_wit_1_split_goal_8.
  - Goal_apply proof_of_sort_colors_entail_wit_1_split_goal_9.
  - Goal_apply proof_of_sort_colors_entail_wit_1_split_goal_10.
  - Goal_apply proof_of_sort_colors_entail_wit_1_split_goal_11.
Qed.

Lemma proof_of_sort_colors_entail_wit_4_1_split_goal_1 : sort_colors_entail_wit_4_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  transitivity (sublist 0 k0 log).
  - eapply ball_prefix_restrict__sort_partition_update with (j:=k); [lia|exact PreH13].
  - exact PreH56.
Qed.

Lemma proof_of_sort_colors_entail_wit_4_1_split_goal_2 : sort_colors_entail_wit_4_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_todo_head__sort_partition_update ps i (high-low+1) ltac:(lia) ltac:(lia)) as Htodo.
  rewrite Htodo in PreH52.
  destruct (ball_partition_footprint__sort_partition_update _ _ _ _ _ _ _ _ _ _ _ _ PreH52)
    as [Hcarry [Hy [He Hdis]]].
  assert (Hcap : k1 <= Zlength log1).
  { rewrite PreH16. eapply Z.le_trans; [eapply (ball_call_budget__sort_partition_update m low high i k0 k k1);lia|exact PreH25]. }
  eapply ball_log_compose__sort_partition_update with
    (r':=cons carry (cons (Znth i ps 0) (cons e nil))) (a:=log) (j:=k); eauto; try lia.
  intros p Hp. destruct Hp as [E | [E | [E | []]]]; subst p; auto.
Qed.

Lemma proof_of_sort_colors_entail_wit_4_1_split_goal_3 : sort_colors_entail_wit_4_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hcap : k1 <= Zlength log1).
  { rewrite PreH16. eapply Z.le_trans; [eapply (ball_call_budget__sort_partition_update m low high i k0 k k1);lia|exact PreH25]. }
  eapply ball_run_log_compose__sort_partition_update with (a:=log) (j:=k); eauto;lia.
Qed.

Lemma proof_of_sort_colors_entail_wit_4_1_split_goal_4 : sort_colors_entail_wit_4_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_todo_head__sort_partition_update ps i (high-low+1) ltac:(lia) ltac:(lia)) as Htodo.
  rewrite Htodo in PreH52.
  destruct (ball_partition_footprint__sort_partition_update _ _ _ _ _ _ _ _ _ _ _ _ PreH52)
    as [Hcarry [Hy [He Hdis]]].
  eapply ball_frame_trans__sort_partition_update; [exact PreH53|].
  eapply ball_frame_widen__sort_partition_update; [|exact PreH10].
  intros p Hp. destruct Hp as [E | [E | [E | []]]]; subst p; auto.
Qed.

Lemma proof_of_sort_colors_entail_wit_4_1_split_goal_5 : sort_colors_entail_wit_4_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_todo_head__sort_partition_update ps i (high-low+1) ltac:(lia) ltac:(lia)) as Htodo.
  rewrite Htodo in PreH52.
  destruct (ball_partition_footprint__sort_partition_update _ _ _ _ _ _ _ _ _ _ _ _ PreH52)
    as [Hcarry [Hy [He Hdis]]].
  assert (Hbounds : forall p, List.In p (app ps (cons e0 nil)) -> 0 <= p < 52).
  { apply ball_region_bounds__sort_partition_update; [intros j Hj; apply PreH29;lia|lia]. }
  rewrite <- PreH31. subst side.
  eapply ball_sort_partition_left__sort_partition_update with (n:=50) (b:=b) (h:=h) (ops:=sublist k k1 log1); eauto;lia.
Qed.

Lemma proof_of_sort_colors_entail_wit_4_1_split_goal_6 : sort_colors_entail_wit_4_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_todo_head__sort_partition_update ps i (high-low+1) ltac:(lia) ltac:(lia)) as Htodo.
  rewrite Htodo in PreH52.
  destruct (ball_partition_footprint__sort_partition_update _ _ _ _ _ _ _ _ _ _ _ _ PreH52)
    as [Hcarry [Hy [He Hdis]]].
  assert (Hbounds : forall p, List.In p (app ps (cons e0 nil)) -> 0 <= p < 52).
  { apply ball_region_bounds__sort_partition_update; [intros j Hj; apply PreH29;lia|lia]. }
  assert (Hlen : Zlength h = 52) by (destruct PreH49 as [_ [_ H]];exact H).
  rewrite PreH4.
  eapply ball_frame_trans__sort_partition_update; [exact PreH51|].
  eapply ball_frame_trans__sort_partition_update.
  - apply ball_frame_replace__sort_partition_update with (p:=Znth i ps 0) (v:=0); [rewrite Hlen;apply Hbounds;exact Hy|exact Hy].
  - apply ball_frame_replace__sort_partition_update.
    + rewrite Zlength_replace_Znth,Hlen. apply Hbounds;exact He.
    + exact He.
Qed.

Lemma proof_of_sort_colors_entail_wit_4_1_split_goal_7 : sort_colors_entail_wit_4_1_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_todo_head__sort_partition_update ps i (high-low+1) ltac:(lia) ltac:(lia)) as Htodo.
  rewrite Htodo in PreH52.
  destruct (ball_partition_footprint__sort_partition_update _ _ _ _ _ _ _ _ _ _ _ _ PreH52)
    as [Hcarry [Hy [He Hdis]]].
  assert (Hbounds : forall p, List.In p (app ps (cons e0 nil)) -> 0 <= p < 52).
  { apply ball_region_bounds__sort_partition_update; [intros j Hj; apply PreH29;lia|lia]. }
  assert (Hlen : Zlength h = 52) by (destruct PreH49 as [_ [_ H]];exact H).
  eapply ball_heights_update__sort_partition_update with (e:=e) (h:=h).
  - exact PreH50.
  - intros p Hp. rewrite Hlen. apply Hbounds;auto.
  - rewrite Hlen. apply Hbounds;exact He.
  - rewrite Hlen. apply Hbounds;exact Hy.
  - intro E. rewrite E in PreH8. lia.
  - exact PreH4.
Qed.

Lemma proof_of_sort_colors_entail_wit_4_1_split_goal_8 : sort_colors_entail_wit_4_1_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH29 i ltac:(lia)). lia.
Qed.

Lemma proof_of_sort_colors_entail_wit_4_1_split_goal_9 : sort_colors_entail_wit_4_1_split_goal_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH29 i ltac:(lia)). lia.
Qed.

Lemma proof_of_sort_colors_entail_wit_4_1_split_goal_10 : sort_colors_entail_wit_4_1_split_goal_10.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_sort_colors_entail_wit_4_1_split_goal_11 : sort_colors_entail_wit_4_1_split_goal_11.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app_cons, PreH42. reflexivity.
Qed.

Lemma proof_of_sort_colors_entail_wit_4_1 : sort_colors_entail_wit_4_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_colors_entail_wit_4_1_split_goal_1.
  - Goal_apply proof_of_sort_colors_entail_wit_4_1_split_goal_2.
  - Goal_apply proof_of_sort_colors_entail_wit_4_1_split_goal_3.
  - Goal_apply proof_of_sort_colors_entail_wit_4_1_split_goal_4.
  - Goal_apply proof_of_sort_colors_entail_wit_4_1_split_goal_5.
  - Goal_apply proof_of_sort_colors_entail_wit_4_1_split_goal_6.
  - Goal_apply proof_of_sort_colors_entail_wit_4_1_split_goal_7.
  - Goal_apply proof_of_sort_colors_entail_wit_4_1_split_goal_8.
  - Goal_apply proof_of_sort_colors_entail_wit_4_1_split_goal_9.
  - Goal_apply proof_of_sort_colors_entail_wit_4_1_split_goal_10.
  - Goal_apply proof_of_sort_colors_entail_wit_4_1_split_goal_11.
Qed.

Lemma proof_of_sort_colors_entail_wit_4_2_split_goal_1 : sort_colors_entail_wit_4_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  transitivity (sublist 0 k0 log).
  - eapply ball_prefix_restrict__sort_partition_update with (j:=k); [lia|exact PreH13].
  - exact PreH56.
Qed.

Lemma proof_of_sort_colors_entail_wit_4_2_split_goal_2 : sort_colors_entail_wit_4_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_todo_head__sort_partition_update ps i (high-low+1) ltac:(lia) ltac:(lia)) as Htodo.
  rewrite Htodo in PreH52.
  destruct (ball_partition_footprint__sort_partition_update _ _ _ _ _ _ _ _ _ _ _ _ PreH52)
    as [Hcarry [Hy [He Hdis]]].
  assert (Hcap : k1 <= Zlength log1).
  { rewrite PreH16. eapply Z.le_trans; [eapply (ball_call_budget__sort_partition_update m low high i k0 k k1);lia|exact PreH25]. }
  eapply ball_log_compose__sort_partition_update with
    (r':=cons carry (cons (Znth i ps 0) (cons e nil))) (a:=log) (j:=k); eauto; try lia.
  intros p Hp. destruct Hp as [E | [E | [E | []]]]; subst p; auto.
Qed.

Lemma proof_of_sort_colors_entail_wit_4_2_split_goal_3 : sort_colors_entail_wit_4_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hcap : k1 <= Zlength log1).
  { rewrite PreH16. eapply Z.le_trans; [eapply (ball_call_budget__sort_partition_update m low high i k0 k k1);lia|exact PreH25]. }
  eapply ball_run_log_compose__sort_partition_update with (a:=log) (j:=k); eauto;lia.
Qed.

Lemma proof_of_sort_colors_entail_wit_4_2_split_goal_4 : sort_colors_entail_wit_4_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_todo_head__sort_partition_update ps i (high-low+1) ltac:(lia) ltac:(lia)) as Htodo.
  rewrite Htodo in PreH52.
  destruct (ball_partition_footprint__sort_partition_update _ _ _ _ _ _ _ _ _ _ _ _ PreH52)
    as [Hcarry [Hy [He Hdis]]].
  eapply ball_frame_trans__sort_partition_update; [exact PreH53|].
  eapply ball_frame_widen__sort_partition_update; [|exact PreH10].
  intros p Hp. destruct Hp as [E | [E | [E | []]]]; subst p; auto.
Qed.

Lemma proof_of_sort_colors_entail_wit_4_2_split_goal_5 : sort_colors_entail_wit_4_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_todo_head__sort_partition_update ps i (high-low+1) ltac:(lia) ltac:(lia)) as Htodo.
  rewrite Htodo in PreH52.
  destruct (ball_partition_footprint__sort_partition_update _ _ _ _ _ _ _ _ _ _ _ _ PreH52)
    as [Hcarry [Hy [He Hdis]]].
  assert (Hbounds : forall p, List.In p (app ps (cons e0 nil)) -> 0 <= p < 52).
  { apply ball_region_bounds__sort_partition_update; [intros j Hj; apply PreH29;lia|lia]. }
  rewrite <- PreH31. subst side.
  eapply ball_sort_partition_right__sort_partition_update with (n:=50) (b:=b) (h:=h) (ops:=sublist k k1 log1); eauto;lia.
Qed.

Lemma proof_of_sort_colors_entail_wit_4_2_split_goal_6 : sort_colors_entail_wit_4_2_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_todo_head__sort_partition_update ps i (high-low+1) ltac:(lia) ltac:(lia)) as Htodo.
  rewrite Htodo in PreH52.
  destruct (ball_partition_footprint__sort_partition_update _ _ _ _ _ _ _ _ _ _ _ _ PreH52)
    as [Hcarry [Hy [He Hdis]]].
  assert (Hbounds : forall p, List.In p (app ps (cons e0 nil)) -> 0 <= p < 52).
  { apply ball_region_bounds__sort_partition_update; [intros j Hj; apply PreH29;lia|lia]. }
  assert (Hlen : Zlength h = 52) by (destruct PreH49 as [_ [_ H]];exact H).
  rewrite PreH4.
  eapply ball_frame_trans__sort_partition_update; [exact PreH51|].
  eapply ball_frame_trans__sort_partition_update.
  - apply ball_frame_replace__sort_partition_update with (p:=Znth i ps 0) (v:=0); [rewrite Hlen;apply Hbounds;exact Hy|exact Hy].
  - apply ball_frame_replace__sort_partition_update.
    + rewrite Zlength_replace_Znth,Hlen. apply Hbounds;exact He.
    + exact He.
Qed.

Lemma proof_of_sort_colors_entail_wit_4_2_split_goal_7 : sort_colors_entail_wit_4_2_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_todo_head__sort_partition_update ps i (high-low+1) ltac:(lia) ltac:(lia)) as Htodo.
  rewrite Htodo in PreH52.
  destruct (ball_partition_footprint__sort_partition_update _ _ _ _ _ _ _ _ _ _ _ _ PreH52)
    as [Hcarry [Hy [He Hdis]]].
  assert (Hbounds : forall p, List.In p (app ps (cons e0 nil)) -> 0 <= p < 52).
  { apply ball_region_bounds__sort_partition_update; [intros j Hj; apply PreH29;lia|lia]. }
  assert (Hlen : Zlength h = 52) by (destruct PreH49 as [_ [_ H]];exact H).
  eapply ball_heights_update__sort_partition_update with (e:=e) (h:=h).
  - exact PreH50.
  - intros p Hp. rewrite Hlen. apply Hbounds;auto.
  - rewrite Hlen. apply Hbounds;exact He.
  - rewrite Hlen. apply Hbounds;exact Hy.
  - intro E. rewrite E in PreH8. lia.
  - exact PreH4.
Qed.

Lemma proof_of_sort_colors_entail_wit_4_2_split_goal_8 : sort_colors_entail_wit_4_2_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH29 i ltac:(lia)). lia.
Qed.

Lemma proof_of_sort_colors_entail_wit_4_2_split_goal_9 : sort_colors_entail_wit_4_2_split_goal_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH29 i ltac:(lia)). lia.
Qed.

Lemma proof_of_sort_colors_entail_wit_4_2_split_goal_10 : sort_colors_entail_wit_4_2_split_goal_10.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_sort_colors_entail_wit_4_2_split_goal_11 : sort_colors_entail_wit_4_2_split_goal_11.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app_cons, PreH43. reflexivity.
Qed.

Lemma proof_of_sort_colors_entail_wit_4_2 : sort_colors_entail_wit_4_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_colors_entail_wit_4_2_split_goal_1.
  - Goal_apply proof_of_sort_colors_entail_wit_4_2_split_goal_2.
  - Goal_apply proof_of_sort_colors_entail_wit_4_2_split_goal_3.
  - Goal_apply proof_of_sort_colors_entail_wit_4_2_split_goal_4.
  - Goal_apply proof_of_sort_colors_entail_wit_4_2_split_goal_5.
  - Goal_apply proof_of_sort_colors_entail_wit_4_2_split_goal_6.
  - Goal_apply proof_of_sort_colors_entail_wit_4_2_split_goal_7.
  - Goal_apply proof_of_sort_colors_entail_wit_4_2_split_goal_8.
  - Goal_apply proof_of_sort_colors_entail_wit_4_2_split_goal_9.
  - Goal_apply proof_of_sort_colors_entail_wit_4_2_split_goal_10.
  - Goal_apply proof_of_sort_colors_entail_wit_4_2_split_goal_11.
Qed.

Lemma proof_of_sort_colors_entail_wit_5_1 : sort_colors_entail_wit_5_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (sublist i (high-low+1) ps = (@nil Z)) as Htodo.
  { unfold sublist. apply skipn_all2. rewrite length_firstn. lia. }
  rewrite Htodo in PreH36.
  assert (i-1 = high-low) as Hi by lia.
  rewrite Hi in PreH29.
  pose proof (proj1 (ball_finish_concrete__sort_partition_exit
    m low high middle (ps ++ (e0 :: nil)) carry lp rp e b h inhabitant
    ltac:(lia) ltac:(lia) ltac:(lia) PreH33 PreH34 PreH36) PreH1) as [Hleft [Hright Hbip]].
  Exists b h log (lp ++ (carry :: nil)) rp k e.
  rewrite <- PreH15.
  replace (middle-low+1) with (left_size+1) by lia.
  replace (high-(middle+1)+1) with right_size by lia.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_sort_colors_entail_wit_5_2 : sort_colors_entail_wit_5_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (sublist i (high-low+1) ps = (@nil Z)) as Htodo.
  { unfold sublist. apply skipn_all2. rewrite length_firstn. lia. }
  rewrite Htodo in PreH36.
  assert (i-1 = high-low) as Hi by lia.
  rewrite Hi in PreH29.
  pose proof (proj2 (ball_finish_concrete__sort_partition_exit
    m low high middle (ps ++ (e0 :: nil)) carry lp rp e b h inhabitant
    ltac:(lia) ltac:(lia) ltac:(lia) PreH33 PreH34 PreH36) (Z.gt_lt _ _ PreH1)) as [Hleft [Hright Hbip]].
  Exists b h log lp (rp ++ (carry :: nil)) k e.
  rewrite <- PreH15.
  replace (middle-low+1) with left_size by lia.
  replace (high-(middle+1)+1) with (right_size+1) by lia.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_sort_colors_return_wit_1_split_goal_1 : sort_colors_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial; rewrite Zsublist_nil by lia; constructor.
Qed.

Lemma proof_of_sort_colors_return_wit_1_split_goal_2 : sort_colors_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial; rewrite Zsublist_nil by lia; apply ball_empty_run__sort_results.
Qed.

Lemma proof_of_sort_colors_return_wit_1_split_goal_3 : sort_colors_return_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial; unfold BallFrame; intros; reflexivity.
Qed.

Lemma proof_of_sort_colors_return_wit_1_split_goal_4 : sort_colors_return_wit_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial; apply ball_base_solved__sort_results; subst; assumption.
Qed.

Lemma proof_of_sort_colors_return_wit_1_split_goal_5 : sort_colors_return_wit_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial; unfold BallFrame; intros; reflexivity.
Qed.

Lemma proof_of_sort_colors_return_wit_1_split_goal_6 : sort_colors_return_wit_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (ball_budget_nonnegative__sort_recursive_pre m low low ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma proof_of_sort_colors_return_wit_1_split_goal_spatial : sort_colors_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with |- context[IntArray.full ?p ?n ?l] =>
    sep_apply_l_atomic (IntArray.full_to_seg p n l);
    sep_apply_l_atomic (IntArray.seg_to_undef_seg p 0 n l);
    sep_apply_l_atomic (IntArray.undef_seg_merge_to_undef_seg p 0 n 50 ltac:(lia));
    sep_apply_l_atomic (IntArray.undef_seg_to_undef_full p 0 50);
    repeat match goal with |- context[?a+0*?b] => replace (a+0*b) with a by lia end;
    replace (50-0) with 50 by lia;
    cancel (IntArray.undef_full p 50)
  end.
Qed.

Lemma proof_of_sort_colors_return_wit_1 : sort_colors_return_wit_1.
Proof.
  aggressive_pre_process.
  - apply (proof_of_sort_colors_return_wit_1_split_goal_spatial m k0 e0 ps h0 b0 log0 low high poles); assumption.
  - apply (proof_of_sort_colors_return_wit_1_split_goal_1 m k0 e0 ps h0 b0 log0 low high poles); assumption.
  - apply (proof_of_sort_colors_return_wit_1_split_goal_2 m k0 e0 ps h0 b0 log0 low high poles); assumption.
  - apply (proof_of_sort_colors_return_wit_1_split_goal_3 m k0 e0 ps h0 b0 log0 low high poles); assumption.
  - apply (proof_of_sort_colors_return_wit_1_split_goal_4 m k0 e0 ps h0 b0 log0 low high poles); assumption.
  - apply (proof_of_sort_colors_return_wit_1_split_goal_5 m k0 e0 ps h0 b0 log0 low high poles); assumption.
  - apply (proof_of_sort_colors_return_wit_1_split_goal_6 m k0 e0 ps h0 b0 log0 low high poles); assumption.
Qed.

Lemma proof_of_sort_colors_return_wit_2_split_goal_1 : sort_colors_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H1:sublist 0 ?k1 ?l2=sublist 0 ?k1 ?l1,
    H2:sublist 0 ?k ?l1=sublist 0 ?k ?l,
    H3:sublist 0 ?k0 ?l=sublist 0 ?k0 ?l0
    |- sublist 0 ?k0 ?l2=sublist 0 ?k0 ?l0 =>
      rewrite (ball_slice_prefix__sort_results l2 l1 k1 0 k0) by (auto; lia);
      rewrite (ball_slice_prefix__sort_results l1 l k 0 k0) by (auto; lia);
      exact H3
  end.
Qed.

Lemma proof_of_sort_colors_return_wit_2_split_goal_2 : sort_colors_return_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with HP:BallBipartition ?m ?lo ?hi ?mid _ _ _ _ _ |- _ =>
    pose proof (ball_sort_budget__sort_results m lo hi mid ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hbudget
  end.
  match goal with
  | HP:BallBipartition ?m ?lo ?hi ?mid ?r ?lp ?rp ?e ?s,
    HL:BallRegionSolved ?m ?lo ?mid (?lp++?es) ?e1 ?t |- _ =>
      pose proof (ball_region_inclusions__sort_results _ _ _ _ _ _ _ _ _ _ _ HP HL) as [HA HB]
  end.
  eapply ball_log_slices__sort_results; [| |eassumption| |].
  - lia.
  - split; lia.
  - eapply ball_log_slices__sort_results; [| |eassumption|eassumption|].
    + lia.
    + split; lia.
    + eapply ball_log_widen__sort_results; [exact HA|eassumption].
  - eapply ball_log_widen__sort_results; [exact HB|eassumption].
Qed.

Lemma proof_of_sort_colors_return_wit_2_split_goal_3 : sort_colors_return_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with HP:BallBipartition ?m ?lo ?hi ?mid _ _ _ _ _ |- _ =>
    pose proof (ball_sort_budget__sort_results m lo hi mid ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hbudget
  end.
  eapply ball_run_slices__sort_results; [| |eassumption| |eassumption].
  - lia.
  - split; lia.
  - eapply ball_run_slices__sort_results; [| |eassumption|eassumption|eassumption].
    + lia.
    + split; lia.
Qed.

Lemma proof_of_sort_colors_return_wit_2_split_goal_4 : sort_colors_return_wit_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | HP:BallBipartition ?m ?lo ?hi ?mid ?r ?lp ?rp ?e ?s,
    HL:BallRegionSolved ?m ?lo ?mid (?lp++?es) ?e1 ?t |- _ =>
      pose proof (ball_region_inclusions__sort_results _ _ _ _ _ _ _ _ _ _ _ HP HL) as [HA HB]
  end.
  eapply ball_frame_chain__sort_results; [exact HA|exact HB|eassumption|eassumption|eassumption].
Qed.

Lemma proof_of_sort_colors_return_wit_2_split_goal_5 : sort_colors_return_wit_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  eapply ball_merge_solved_regions__sort_results; [|eassumption|eassumption|eassumption|eassumption].
  eapply ball_poles_positive__sort_results; [lia|eassumption|].
    intros j Hj. match goal with H:forall i:Z, _ -> _ |- _ => apply H; lia end.
Qed.

Lemma proof_of_sort_colors_return_wit_2_split_goal_6 : sort_colors_return_wit_2_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | HP:BallBipartition ?m ?lo ?hi ?mid ?r ?lp ?rp ?e ?s,
    HL:BallRegionSolved ?m ?lo ?mid (?lp++?es) ?e1 ?t |- _ =>
      pose proof (ball_region_inclusions__sort_results _ _ _ _ _ _ _ _ _ _ _ HP HL) as [HA HB]
  end.
  eapply ball_frame_chain__sort_results; [exact HA|exact HB|eassumption|eassumption|eassumption].
Qed.

Lemma proof_of_sort_colors_return_wit_2_split_goal_7 : sort_colors_return_wit_2_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  eapply ball_merge_heights__sort_results;
    [|eassumption|eassumption|eapply ball_solved_empty_in__sort_results; eassumption|eassumption|eassumption|eassumption].
  eapply ball_poles_positive__sort_results; [lia|eassumption|].
    intros j Hj. match goal with H:forall i:Z, _ -> _ |- _ => apply H; lia end.
Qed.

Lemma proof_of_sort_colors_return_wit_2_split_goal_8 : sort_colors_return_wit_2_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with HP:BallBipartition ?m ?lo ?hi ?mid _ _ _ _ _ |- _ =>
    pose proof (ball_sort_budget__sort_results m lo hi mid ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
  end. lia.
Qed.

Lemma proof_of_sort_colors_return_wit_2_split_goal_spatial : sort_colors_return_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with |- context[IntArray.full ?p ?n ?l] =>
    sep_apply_l_atomic (IntArray.full_to_seg p n l);
    sep_apply_l_atomic (IntArray.seg_to_undef_seg p 0 n l);
    sep_apply_l_atomic (IntArray.undef_seg_merge_to_undef_seg p 0 n 50 ltac:(lia));
    sep_apply_l_atomic (IntArray.undef_seg_to_undef_full p 0 50);
    repeat match goal with |- context[?a+0*?b] => replace (a+0*b) with a by lia end;
    replace (50-0) with 50 by lia;
    cancel (IntArray.undef_full p 50)
  end.
Qed.

Lemma proof_of_sort_colors_return_wit_2 : sort_colors_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_colors_return_wit_2_split_goal_spatial.
  - Goal_apply proof_of_sort_colors_return_wit_2_split_goal_1.
  - Goal_apply proof_of_sort_colors_return_wit_2_split_goal_2.
  - Goal_apply proof_of_sort_colors_return_wit_2_split_goal_3.
  - Goal_apply proof_of_sort_colors_return_wit_2_split_goal_4.
  - Goal_apply proof_of_sort_colors_return_wit_2_split_goal_5.
  - Goal_apply proof_of_sort_colors_return_wit_2_split_goal_6.
  - Goal_apply proof_of_sort_colors_return_wit_2_split_goal_7.
  - Goal_apply proof_of_sort_colors_return_wit_2_split_goal_8.
Qed.

Lemma proof_of_sort_colors_partial_solve_wit_3_pure_split_goal_1 : sort_colors_partial_solve_wit_3_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (dump_pre_spatial; eapply (ball_sort_call_budget__sort_entry m low high i k0 k); eauto; lia).
Qed.

Lemma proof_of_sort_colors_partial_solve_wit_3_pure_split_goal_2 : sort_colors_partial_solve_wit_3_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (dump_pre_spatial; specialize (PreH32 i ltac:(lia)); lia).
Qed.

Lemma proof_of_sort_colors_partial_solve_wit_3_pure_split_goal_3 : sort_colors_partial_solve_wit_3_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (dump_pre_spatial; specialize (PreH32 i ltac:(lia)); lia).
Qed.

Lemma proof_of_sort_colors_partial_solve_wit_3_pure_split_goal_4 : sort_colors_partial_solve_wit_3_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (dump_pre_spatial;
    assert (Hy : In (Znth i ps 0) (sublist i (high-low+1) ps)) by
      (replace (Znth i ps 0) with (Znth 0 (sublist i (high-low+1) ps) 0);
       [apply ball_nth_in__sort_entry; rewrite Zlength_sublist by lia; lia
       |rewrite Znth_sublist by lia; f_equal; lia]);
    pose proof (ball_partition_call__sort_entry m low high middle
      (ps ++ cons e0 nil) carry lp rp (sublist i (high-low+1) ps)
      e (BallStacks b h) h (Znth i ps 0) PreH55 PreH53 Hy) as Hcall;
    tauto).
Qed.

Lemma proof_of_sort_colors_partial_solve_wit_3_pure_split_goal_5 : sort_colors_partial_solve_wit_3_pure_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (dump_pre_spatial;
    assert (Hy : In (Znth i ps 0) (sublist i (high-low+1) ps)) by
      (replace (Znth i ps 0) with (Znth 0 (sublist i (high-low+1) ps) 0);
       [apply ball_nth_in__sort_entry; rewrite Zlength_sublist by lia; lia
       |rewrite Znth_sublist by lia; f_equal; lia]);
    pose proof (ball_partition_call__sort_entry m low high middle
      (ps ++ cons e0 nil) carry lp rp (sublist i (high-low+1) ps)
      e (BallStacks b h) h (Znth i ps 0) PreH55 PreH53 Hy) as Hcall;
    tauto).
Qed.

Lemma proof_of_sort_colors_partial_solve_wit_3_pure_split_goal_6 : sort_colors_partial_solve_wit_3_pure_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (dump_pre_spatial;
    assert (Hy : In (Znth i ps 0) (sublist i (high-low+1) ps)) by
      (replace (Znth i ps 0) with (Znth 0 (sublist i (high-low+1) ps) 0);
       [apply ball_nth_in__sort_entry; rewrite Zlength_sublist by lia; lia
       |rewrite Znth_sublist by lia; f_equal; lia]);
    pose proof (ball_partition_call__sort_entry m low high middle
      (ps ++ cons e0 nil) carry lp rp (sublist i (high-low+1) ps)
      e (BallStacks b h) h (Znth i ps 0) PreH55 PreH53 Hy) as Hcall;
    tauto).
Qed.

Lemma proof_of_sort_colors_partial_solve_wit_3_pure_split_goal_7 : sort_colors_partial_solve_wit_3_pure_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (dump_pre_spatial;
    assert (Hy : In (Znth i ps 0) (sublist i (high-low+1) ps)) by
      (replace (Znth i ps 0) with (Znth 0 (sublist i (high-low+1) ps) 0);
       [apply ball_nth_in__sort_entry; rewrite Zlength_sublist by lia; lia
       |rewrite Znth_sublist by lia; f_equal; lia]);
    pose proof (ball_partition_call__sort_entry m low high middle
      (ps ++ cons e0 nil) carry lp rp (sublist i (high-low+1) ps)
      e (BallStacks b h) h (Znth i ps 0) PreH55 PreH53 Hy) as Hcall;
    tauto).
Qed.

Lemma proof_of_sort_colors_partial_solve_wit_3_pure_split_goal_8 : sort_colors_partial_solve_wit_3_pure_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (dump_pre_spatial;
    assert (Hy : In (Znth i ps 0) (sublist i (high-low+1) ps)) by
      (replace (Znth i ps 0) with (Znth 0 (sublist i (high-low+1) ps) 0);
       [apply ball_nth_in__sort_entry; rewrite Zlength_sublist by lia; lia
       |rewrite Znth_sublist by lia; f_equal; lia]);
    pose proof (ball_partition_call__sort_entry m low high middle
      (ps ++ cons e0 nil) carry lp rp (sublist i (high-low+1) ps)
      e (BallStacks b h) h (Znth i ps 0) PreH55 PreH53 Hy) as Hcall;
    tauto).
Qed.

Lemma proof_of_sort_colors_partial_solve_wit_3_pure_split_goal_9 : sort_colors_partial_solve_wit_3_pure_split_goal_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (dump_pre_spatial;
    assert (Hy : In (Znth i ps 0) (sublist i (high-low+1) ps)) by
      (replace (Znth i ps 0) with (Znth 0 (sublist i (high-low+1) ps) 0);
       [apply ball_nth_in__sort_entry; rewrite Zlength_sublist by lia; lia
       |rewrite Znth_sublist by lia; f_equal; lia]);
    pose proof (ball_partition_call__sort_entry m low high middle
      (ps ++ cons e0 nil) carry lp rp (sublist i (high-low+1) ps)
      e (BallStacks b h) h (Znth i ps 0) PreH55 PreH53 Hy) as Hcall;
    tauto).
Qed.

Lemma proof_of_sort_colors_partial_solve_wit_3_pure : sort_colors_partial_solve_wit_3_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_colors_partial_solve_wit_3_pure_split_goal_1.
  - Goal_apply proof_of_sort_colors_partial_solve_wit_3_pure_split_goal_2.
  - Goal_apply proof_of_sort_colors_partial_solve_wit_3_pure_split_goal_3.
  - Goal_apply proof_of_sort_colors_partial_solve_wit_3_pure_split_goal_4.
  - Goal_apply proof_of_sort_colors_partial_solve_wit_3_pure_split_goal_5.
  - Goal_apply proof_of_sort_colors_partial_solve_wit_3_pure_split_goal_6.
  - Goal_apply proof_of_sort_colors_partial_solve_wit_3_pure_split_goal_7.
  - Goal_apply proof_of_sort_colors_partial_solve_wit_3_pure_split_goal_8.
  - Goal_apply proof_of_sort_colors_partial_solve_wit_3_pure_split_goal_9.
Qed.

Lemma proof_of_sort_colors_partial_solve_wit_9_pure_split_goal_1 : sort_colors_partial_solve_wit_9_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (ball_sort_quot_budget__sort_recursive_pre m low high
    ltac:(lia) ltac:(lia) ltac:(lia)) as Hb.
  pose proof (ball_budget_nonnegative__sort_recursive_pre m
    (Z.quot (low+high) 2+1) high ltac:(lia) ltac:(lia)) as Hright.
  lia.
Qed.

Lemma proof_of_sort_colors_partial_solve_wit_9_pure_split_goal_2 : sort_colors_partial_solve_wit_9_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  destruct PreH47 as [_ [_ [Hlength _]]]. lia.
Qed.

Lemma proof_of_sort_colors_partial_solve_wit_9_pure_split_goal_3 : sort_colors_partial_solve_wit_9_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  destruct PreH47 as [_ [Hperm [Hlength _]]].
  intros j Hj.
  assert (Hmem : In (Znth j lp 0) lp) by
    (apply ball_nth_member__sort_recursive_pre; lia).
  assert (Hin : In (Znth j lp 0) (ps ++ (@cons Z e0 (@nil Z)))).
  { eapply Permutation_in; [exact Hperm|]. apply in_or_app; left; exact Hmem. }
  eapply (ball_original_bounds__sort_recursive_pre ps e0); [|lia|exact Hin].
  intros jj Hjj. apply PreH29. lia.
Qed.

Lemma proof_of_sort_colors_partial_solve_wit_9_pure_split_goal_4 : sort_colors_partial_solve_wit_9_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  eapply ball_region_heights_restrict__sort_recursive_pre; [exact PreH45|].
  destruct PreH47 as [_ [Hperm _]].
  intros p Hp. apply in_app_or in Hp.
  eapply Permutation_in; [exact Hperm|].
  destruct Hp as [Hp|Hp].
  - apply in_or_app; left; exact Hp.
  - apply in_or_app; right. apply in_or_app; right; exact Hp.
Qed.

Lemma proof_of_sort_colors_partial_solve_wit_9_pure_split_goal_5 : sort_colors_partial_solve_wit_9_pure_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  replace (Z.quot (low+high) 2) with middle by lia.
  exact (proj1 (ball_bipartition_subregions__sort_recursive_pre
    m low high middle (ps ++ (@cons Z e0 (@nil Z))) lp rp e (BallStacks b h)
    ltac:(lia) PreH47)).
Qed.

Lemma proof_of_sort_colors_partial_solve_wit_9_pure : sort_colors_partial_solve_wit_9_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_colors_partial_solve_wit_9_pure_split_goal_1.
  - Goal_apply proof_of_sort_colors_partial_solve_wit_9_pure_split_goal_2.
  - Goal_apply proof_of_sort_colors_partial_solve_wit_9_pure_split_goal_3.
  - Goal_apply proof_of_sort_colors_partial_solve_wit_9_pure_split_goal_4.
  - Goal_apply proof_of_sort_colors_partial_solve_wit_9_pure_split_goal_5.
Qed.

Lemma proof_of_sort_colors_partial_solve_wit_10_pure_split_goal_1 : sort_colors_partial_solve_wit_10_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (ball_sort_quot_budget__sort_recursive_pre m low high
    ltac:(lia) ltac:(lia) ltac:(lia)) as Hb.
  replace (Z.quot (low+high) 2) with middle in Hb |- * by lia.
  lia.
Qed.

Lemma proof_of_sort_colors_partial_solve_wit_10_pure_split_goal_2 : sort_colors_partial_solve_wit_10_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  destruct PreH63 as [_ [_ [_ [Hlength _]]]]. lia.
Qed.

Lemma proof_of_sort_colors_partial_solve_wit_10_pure_split_goal_3 : sort_colors_partial_solve_wit_10_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  destruct PreH63 as [_ [Hperm [_ [Hlength _]]]].
  intros j Hj.
  assert (Hmem : In (Znth j rp 0) rp) by
    (apply ball_nth_member__sort_recursive_pre; lia).
  assert (Hin : In (Znth j rp 0) (ps ++ (@cons Z e0 (@nil Z)))).
  { eapply Permutation_in; [exact Hperm|]. apply in_or_app; right.
    apply in_or_app; left; exact Hmem. }
  eapply (ball_original_bounds__sort_recursive_pre ps e0); [|lia|exact Hin].
  intros jj Hjj. apply PreH45. lia.
Qed.

Lemma proof_of_sort_colors_partial_solve_wit_10_pure_split_goal_4 : sort_colors_partial_solve_wit_10_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (ball_after_left__sort_recursive_pre m low high middle
    (ps ++ (@cons Z e0 (@nil Z))) lp rp e e1 (BallStacks b h) (BallStacks b1 h1) h h1
    ltac:(lia) PreH63 (proj1 PreH26) PreH61 PreH24 PreH27 PreH25
    (ball_stacks_length__sort_recursive_pre b h PreH60)
    (ball_stacks_length__sort_recursive_pre b1 h1 PreH23)
    (proj2 (proj2 PreH60)) (proj2 (proj2 PreH23))
    ltac:(intros p Hp;
      assert (Hps : forall j, 0 <= j < Zlength ps -> 1 <= Znth j ps 0 <= 51)
        by (intros j Hj; apply PreH45; lia);
      pose proof (ball_original_bounds__sort_recursive_pre ps e0 Hps ltac:(lia) p Hp); lia)) as Hafter.
  exact (proj1 Hafter).
Qed.

Lemma proof_of_sort_colors_partial_solve_wit_10_pure_split_goal_5 : sort_colors_partial_solve_wit_10_pure_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (ball_after_left__sort_recursive_pre m low high middle
    (ps ++ (@cons Z e0 (@nil Z))) lp rp e e1 (BallStacks b h) (BallStacks b1 h1) h h1
    ltac:(lia) PreH63 (proj1 PreH26) PreH61 PreH24 PreH27 PreH25
    (ball_stacks_length__sort_recursive_pre b h PreH60)
    (ball_stacks_length__sort_recursive_pre b1 h1 PreH23)
    (proj2 (proj2 PreH60)) (proj2 (proj2 PreH23))
    ltac:(intros p Hp;
      assert (Hps : forall j, 0 <= j < Zlength ps -> 1 <= Znth j ps 0 <= 51)
        by (intros j Hj; apply PreH45; lia);
      pose proof (ball_original_bounds__sort_recursive_pre ps e0 Hps ltac:(lia) p Hp); lia)) as Hafter.
  replace (Z.quot (low+high) 2) with middle by lia.
  exact (proj2 Hafter).
Qed.

Lemma proof_of_sort_colors_partial_solve_wit_10_pure : sort_colors_partial_solve_wit_10_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_colors_partial_solve_wit_10_pure_split_goal_1.
  - Goal_apply proof_of_sort_colors_partial_solve_wit_10_pure_split_goal_2.
  - Goal_apply proof_of_sort_colors_partial_solve_wit_10_pure_split_goal_3.
  - Goal_apply proof_of_sort_colors_partial_solve_wit_10_pure_split_goal_4.
  - Goal_apply proof_of_sort_colors_partial_solve_wit_10_pure_split_goal_5.
Qed.

Lemma proof_of_solve_ball_game_entail_wit_1 : solve_ball_game_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (@nil Z) h0.
  replace (1-1) with 0 by lia.
  rewrite IntArray.seg_empty.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg (&("poles")) 50).
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; auto; intros; lia.
Qed.

Lemma proof_of_solve_ball_game_entail_wit_2 : solve_ball_game_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (ps ++ @cons Z i (@nil Z)) (replace_Znth i m hcur).
  replace (i-1+1) with i by lia.
  replace (i+1-1) with i by lia.
  split_pure_spatial.
  - cancel (IntArray.full (&("height")) 52 (replace_Znth i m hcur)).
    cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    + rewrite Zlength_app_cons. lia.
    + rewrite Zlength_replace_Znth. auto.
    + intros p Hp. destruct (Z.eq_dec p i); subst.
      * rewrite Znth_replace_Znth_Same by lia. reflexivity.
      * rewrite Znth_replace_Znth_Diff by lia. apply PreH15. lia.
    + intros p Hp. rewrite Znth_replace_Znth_Diff by lia. apply PreH16. lia.
    + intros j Hj. destruct (Z_lt_dec j (i-1)).
      * rewrite app_Znth1 by lia. apply PreH17. lia.
      * rewrite app_Znth2 by lia. rewrite PreH8.
        assert (j=i-1) by lia. subst j.
        replace (i-1-(i-1)) with 0 by lia. rewrite Znth0_cons. lia.
Qed.

Lemma proof_of_solve_ball_game_entail_wit_3 : solve_ball_game_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i=n+1) by lia. subst i.
  assert (Heq : replace_Znth (n+1) 0 hcur = BallInitialHeights n m h0).
  { apply ball_initial_heights__solve_setup; auto; lia. }
  rewrite Heq.
  Exists ps.
  replace (n-1+1) with n by lia.
  replace (n+1-1) with n in * by lia.
  split_pure_spatial.
  - cancel (IntArray.full (&("height")) 52 (BallInitialHeights n m h0)).
    cancel.
  - split_pures; dump_pre_spatial; auto.
    + apply initial_state__solve_setup; auto; lia.
    + intros p Hp. rewrite initial_nth__solve_setup by lia.
      destruct (Z_lt_dec p 1), (Z_le_dec p n); lia.
    + rewrite initial_nth__solve_setup by lia.
      destruct (Z_lt_dec (n+1) 1), (Z_le_dec (n+1) n), (Z.eq_dec (n+1) (n+1)); lia.
Qed.

Lemma proof_of_solve_ball_game_return_wit_1_split_goal_1 : solve_ball_game_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | Hr : BallRegionSolved ?m 1 ?n (?ps ++ cons (?n+1) nil) ?e (BallStacks ?b ?h)
    |- BallGameSpec ?n ?m ?input ?k ?log ?b ?h =>
    assert (Hfinal : BallState n m b h /\ BallSolved n m (BallStacks b h))
      by (eapply (ball_global_result__solve_result n m ps e b h); eauto; lia);
    assert (Hactual : BallRun n m input (sublist 0 k log) (BallStacks b h))
      by (eapply (ball_narrow_run__solve_result n m (ps ++ cons (n+1) nil));
          [intros p Hp; apply (proj1 (ball_enum__solve_result n ps ltac:(assumption) ltac:(assumption) p)); exact Hp
          |eassumption|eassumption]);
    destruct Hfinal as [Hstate Hsolved];
    unfold BallGameSpec; split;
      [split; [assumption|pose proof (ball_budget__solve_result n m ltac:(lia) ltac:(lia));lia]
      |split; [exact Hstate|split;assumption]]
  end.
Qed.

Lemma proof_of_solve_ball_game_return_wit_1 : solve_ball_game_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solve_ball_game_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_solve_ball_game_partial_solve_wit_4_pure_split_goal_1 : solve_ball_game_partial_solve_wit_4_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial. apply ball_global_budget__solve_setup; lia.
Qed.

Lemma proof_of_solve_ball_game_partial_solve_wit_4_pure_split_goal_2 : solve_ball_game_partial_solve_wit_4_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial. intros j Hj. rewrite PreH14 by lia. lia.
Qed.

Lemma proof_of_solve_ball_game_partial_solve_wit_4_pure_split_goal_3 : solve_ball_game_partial_solve_wit_4_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial. exact (proj1 PreH18).
Qed.

Lemma proof_of_solve_ball_game_partial_solve_wit_4_pure_split_goal_4 : solve_ball_game_partial_solve_wit_4_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  apply (proj2 (ball_initial_region__solve_setup n m b0 (BallInitialHeights n m h0) ps ltac:(lia) ltac:(lia) PreH13 PreH14 PreH18 PreH19 PreH20 PreH21)).
Qed.

Lemma proof_of_solve_ball_game_partial_solve_wit_4_pure_split_goal_5 : solve_ball_game_partial_solve_wit_4_pure_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  apply (proj1 (ball_initial_region__solve_setup n m b0 (BallInitialHeights n m h0) ps ltac:(lia) ltac:(lia) PreH13 PreH14 PreH18 PreH19 PreH20 PreH21)).
Qed.

Lemma proof_of_solve_ball_game_partial_solve_wit_4_pure : solve_ball_game_partial_solve_wit_4_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_ball_game_partial_solve_wit_4_pure_split_goal_1.
  - Goal_apply proof_of_solve_ball_game_partial_solve_wit_4_pure_split_goal_2.
  - Goal_apply proof_of_solve_ball_game_partial_solve_wit_4_pure_split_goal_3.
  - Goal_apply proof_of_solve_ball_game_partial_solve_wit_4_pure_split_goal_4.
  - Goal_apply proof_of_solve_ball_game_partial_solve_wit_4_pure_split_goal_5.
Qed.
