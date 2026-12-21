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
From SimpleC.EE.LLM_bench.NOIP.y2008.P1057 Require Import ballgame_c_program ballgame_goal.
From SimpleC.EE.LLM_bench.NOIP.y2008.P1057 Require Import ballgame_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2008.P1057.ballgame_lib.
Local Open Scope sac.

Lemma proof_of_ball_game_safety_wit_26_split_goal_1 : ball_game_safety_wit_26_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH14 (i - 1) ltac:(lia)) as [[Hl Hln] Hlu].
  pose proof (PreH14 0 ltac:(lia)) as [[Hr Hrn] Hru].
  assert (Hp : 2 ^ step <= 2 ^ 29) by (apply Z.pow_le_mono_r; lia).
  dump_pre_spatial.
  change (2 ^ 29) with 536870912 in Hp.
  lia.
Qed.

Lemma proof_of_ball_game_safety_wit_26_split_goal_2 : ball_game_safety_wit_26_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH14 (i - 1) ltac:(lia)) as [[Hl Hln] Hlu].
  pose proof (PreH14 0 ltac:(lia)) as [[Hr Hrn] Hru].
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_ball_game_safety_wit_26 : ball_game_safety_wit_26.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_ball_game_safety_wit_26_split_goal_1.
  - Goal_apply proof_of_ball_game_safety_wit_26_split_goal_2.
Qed.

Lemma proof_of_ball_game_safety_wit_27_split_goal_1 : ball_game_safety_wit_27_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH14 (n - 1) ltac:(lia)) as [[Hl Hln] Hlu].
  pose proof (PreH14 (i + 1) ltac:(lia)) as [[Hr Hrn] Hru].
  assert (Hp : 2 ^ step <= 2 ^ 29) by (apply Z.pow_le_mono_r; lia).
  dump_pre_spatial.
  change (2 ^ 29) with 536870912 in Hp.
  lia.
Qed.

Lemma proof_of_ball_game_safety_wit_27_split_goal_2 : ball_game_safety_wit_27_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH14 (n - 1) ltac:(lia)) as [[Hl Hln] Hlu].
  pose proof (PreH14 (i + 1) ltac:(lia)) as [[Hr Hrn] Hru].
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_ball_game_safety_wit_27 : ball_game_safety_wit_27.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_ball_game_safety_wit_27_split_goal_1.
  - Goal_apply proof_of_ball_game_safety_wit_27_split_goal_2.
Qed.

Lemma proof_of_ball_game_safety_wit_28_split_goal_1 : ball_game_safety_wit_28_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH14 (i - 1) ltac:(lia)) as [[Hl Hln] Hlu].
  pose proof (PreH14 (i + 1) ltac:(lia)) as [[Hr Hrn] Hru].
  assert (Hp : 2 ^ step <= 2 ^ 29) by (apply Z.pow_le_mono_r; lia).
  dump_pre_spatial.
  change (2 ^ 29) with 536870912 in Hp.
  lia.
Qed.

Lemma proof_of_ball_game_safety_wit_28_split_goal_2 : ball_game_safety_wit_28_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH14 (i - 1) ltac:(lia)) as [[Hl Hln] Hlu].
  pose proof (PreH14 (i + 1) ltac:(lia)) as [[Hr Hrn] Hru].
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_ball_game_safety_wit_28 : ball_game_safety_wit_28.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_ball_game_safety_wit_28_split_goal_1.
  - Goal_apply proof_of_ball_game_safety_wit_28_split_goal_2.
Qed.

Lemma proof_of_ball_game_entail_wit_1_split_goal_1 : ball_game_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
Qed.

Lemma proof_of_ball_game_entail_wit_1_split_goal_2 : ball_game_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(reflexivity).
Qed.

Lemma proof_of_ball_game_entail_wit_1 : ball_game_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_ball_game_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_ball_game_entail_wit_1_split_goal_2.
Qed.

Lemma proof_of_ball_game_entail_wit_3 : ball_game_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Ei : i = n) by lia. rewrite Ei in *.
  Exists a 0 n.
  try rewrite IntArray.undef_seg_empty.
  split_pure_spatial.
  - unfold IntArray.full, IntArray.seg, indexed_full.
    sepcon_right_assoc. cancel.
  - split_pures; dump_pre_spatial; try lia.
    intros k Hk. rewrite PreH9 by assumption.
    rewrite ball_count_zero__walk_recurrence.
    destruct (Z.eq_dec k 0); simpl; intuition lia.
Qed.

Lemma proof_of_ball_game_entail_wit_4_split_goal_1 : ball_game_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
Qed.

Lemma proof_of_ball_game_entail_wit_4_split_goal_2 : ball_game_entail_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(reflexivity).
Qed.

Lemma proof_of_ball_game_entail_wit_4 : ball_game_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_ball_game_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_ball_game_entail_wit_4_split_goal_2.
Qed.



Lemma proof_of_ball_game_entail_wit_5_1_split_goal_spatial : ball_game_entail_wit_5_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hfunctional : forall current_pre : Z,  (IntArray.seg next 0 (i + 1 ) (app (b) ((cons (((Znth (i - 1 ) a 0) + (Znth 0 a 0) )) ((@nil Z))))) )
  **  (IntArray.full current_pre n a )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current_pre)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
|--
  EX (b: (@list Z))  (a: (@list Z))  (i: Z)  (step: Z) ,
  “ (3 <= n) ”
  &&  “ (n <= 30) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 30) ”
  &&  “ (0 <= step) ”
  &&  “ (step < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ ((Zlength (a)) = n) ”
  &&  “ ((Zlength (b)) = i) ”
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((((Znth (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= (Znth (k) (a) (0)))) /\ ((Znth (k) (a) (0)) <= (2^step)))) ”
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((((Znth (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= (Znth (k) (b) (0)))) /\ ((Znth (k) (b) (0)) <= (2^(step + 1 ))))) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current_pre)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full current_pre n a )
  **  (IntArray.seg next 0 i b )
  **  (IntArray.undef_seg next i n )
  ).
  { intro current_pre.
    Exists (app b (cons (Znth (i-1) a 0 + Znth 0 a 0) nil)) a (i+1) step.
    split_pure_spatial.
    - replace (i+1) with n by lia.
      rewrite IntArray.undef_seg_empty. sepcon_right_assoc. cancel. cancel emp.
    - split_pures; dump_pre_spatial; try lia; try assumption.
      pose proof (ball_row_extend__walk_recurrence n step i a b
          PreH5 PreH9 ltac:(lia) PreH14 PreH15 PreH16) as Hr.
        destruct (Z.eq_dec i 0); [contradiction|].
        destruct (Z.eq_dec i (n-1)); [exact Hr|contradiction].
  }  replace (i+1) with n by lia.
  rewrite IntArray.undef_seg_empty. cancel.
Qed.

Lemma proof_of_ball_game_entail_wit_5_1_split_goal_1 : ball_game_entail_wit_5_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ball_row_extend__walk_recurrence n step i a b
    PreH5 PreH9 ltac:(lia) PreH14 PreH15 PreH16) as Hr.
  destruct (Z.eq_dec i 0); [contradiction|].
  destruct (Z.eq_dec i (n-1)); [apply Hr; lia|contradiction].
Qed.

Lemma proof_of_ball_game_entail_wit_5_1 : ball_game_entail_wit_5_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_ball_game_entail_wit_5_1_split_goal_spatial.
  - Goal_apply proof_of_ball_game_entail_wit_5_1_split_goal_1.
Qed.

Lemma proof_of_ball_game_entail_wit_5_2 : ball_game_entail_wit_5_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists a (app b (cons (Znth (n-1) a 0 + Znth (i+1) a 0) nil)) step (i+1).
  split_pure_spatial.
  - sepcon_right_assoc. cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + rewrite Zlength_app_cons. lia.
    + pose proof (ball_row_extend__walk_recurrence n step i a b
        PreH4 PreH8 ltac:(lia) PreH13 PreH14 PreH15) as Hr.
      destruct (Z.eq_dec i 0); [|contradiction].
      destruct (Z.eq_dec i (n-1)); [lia|]. exact Hr.
Qed.

Lemma proof_of_ball_game_entail_wit_5_3 : ball_game_entail_wit_5_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists a (app b (cons (Znth (i-1) a 0 + Znth (i+1) a 0) nil)) step (i+1).
  split_pure_spatial.
  - sepcon_right_assoc. cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + rewrite Zlength_app_cons. lia.
    + pose proof (ball_row_extend__walk_recurrence n step i a b
        PreH4 PreH8 ltac:(lia) PreH13 PreH14 PreH15) as Hr.
      destruct (Z.eq_dec i 0); [contradiction|].
      destruct (Z.eq_dec i (n-1)); [contradiction|]. exact Hr.
Qed.

Lemma proof_of_ball_game_entail_wit_6 : ball_game_entail_wit_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i = n) by lia.
  rewrite Hi in *.
  Exists a b step 0.
  split_pure_spatial.
  - rewrite IntArray.undef_seg_empty.
    sep_apply_l_atomic (IntArray.seg_to_full next 0 n b).
    replace (next + 0 * sizeof (INT)) with next by lia.
    replace (n - 0) with n by lia.
    cancel.
  - split_pures; dump_pre_spatial; try lia; auto.
Qed.

Lemma proof_of_ball_game_entail_wit_8_split_goal_1 : ball_game_entail_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite (PreH13 k ltac:(lia)).
  apply PreH12. lia.
Qed.

Lemma proof_of_ball_game_entail_wit_8 : ball_game_entail_wit_8.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_ball_game_entail_wit_8_split_goal_1.
Qed.

Lemma proof_of_ball_game_return_wit_1_split_goal_1 : ball_game_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hs : step = m) by lia.
  subst step.
  exact (proj1 (proj1 (PreH10 0 ltac:(lia)))).
Qed.

Lemma proof_of_ball_game_return_wit_1 : ball_game_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_ball_game_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_ball_game_entail_wit_2_1_split_goal_1 : ball_game_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil in PreH1.
  destruct (Z_lt_dec k i).
  - rewrite app_Znth1 by lia. apply PreH11. lia.
  - assert (k = i) by lia. subst k.
    rewrite app_Znth2 by lia.
    replace (i - Zlength a) with 0 by lia. rewrite Znth0_cons, ball_count_zero__walk_recurrence.
    destruct (Z.eq_dec i 0); lia.
Qed.

Lemma proof_of_ball_game_entail_wit_2_1 : ball_game_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_ball_game_entail_wit_2_1_split_goal_1.
Qed.

Lemma proof_of_ball_game_entail_wit_2_2_split_goal_1 : ball_game_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil in PreH1.
  destruct (Z_lt_dec k i).
  - rewrite app_Znth1 by lia. apply PreH11. lia.
  - assert (k = i) by lia. subst k.
    rewrite app_Znth2 by lia.
    replace (i - Zlength a) with 0 by lia. rewrite Znth0_cons, ball_count_zero__walk_recurrence.
    destruct (Z.eq_dec i 0); lia.
Qed.

Lemma proof_of_ball_game_entail_wit_2_2 : ball_game_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_ball_game_entail_wit_2_2_split_goal_1.
Qed.

Lemma proof_of_ball_game_entail_wit_7_split_goal_1 : ball_game_entail_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec k i) as [->|Hki].
  - rewrite Znth_replace_Znth_Same by lia. reflexivity.
  - rewrite Znth_replace_Znth_Diff by lia. apply PreH14. lia.
Qed.

Lemma proof_of_ball_game_entail_wit_7 : ball_game_entail_wit_7.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_ball_game_entail_wit_7_split_goal_1.
Qed.
