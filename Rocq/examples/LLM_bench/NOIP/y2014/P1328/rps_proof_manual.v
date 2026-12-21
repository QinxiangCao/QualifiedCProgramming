From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2014.P1328 Require Import rps_goal.
From SimpleC.EE.LLM_bench.NOIP.y2014.P1328 Require Import rps_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2014.P1328.rps_lib.
Local Open Scope sac.

Lemma proof_of_rps_win_return_wit_1_split_goal_1 : rps_win_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (y = 0 \/ y = 1 \/ y = 2 \/ y = 3 \/ y = 4) as Hcases by lia.
  destruct Hcases as [-> | [-> | [-> | [-> | ->]]]]; try contradiction; reflexivity.
Qed.

Lemma proof_of_rps_win_return_wit_1 : rps_win_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_rps_win_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_rps_win_return_wit_2_split_goal_1 : rps_win_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (y = 0 \/ y = 1 \/ y = 2 \/ y = 3 \/ y = 4) as Hcases by lia.
  destruct Hcases as [-> | [-> | [-> | [-> | ->]]]]; try contradiction; reflexivity.
Qed.

Lemma proof_of_rps_win_return_wit_2 : rps_win_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_rps_win_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_rps_win_return_wit_3_split_goal_1 : rps_win_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (y = 0 \/ y = 1 \/ y = 2 \/ y = 3 \/ y = 4) as Hcases by lia.
  destruct Hcases as [-> | [-> | [-> | [-> | ->]]]]; try contradiction; reflexivity.
Qed.

Lemma proof_of_rps_win_return_wit_3 : rps_win_return_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_rps_win_return_wit_3_split_goal_1.
Qed.

Lemma proof_of_rps_win_return_wit_4_split_goal_1 : rps_win_return_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (y = 0 \/ y = 1 \/ y = 2 \/ y = 3 \/ y = 4) as Hcases by lia.
  destruct Hcases as [-> | [-> | [-> | [-> | ->]]]]; try contradiction; reflexivity.
Qed.

Lemma proof_of_rps_win_return_wit_4 : rps_win_return_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_rps_win_return_wit_4_split_goal_1.
Qed.

Lemma proof_of_rps_win_return_wit_5_split_goal_1 : rps_win_return_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (y = 0 \/ y = 1 \/ y = 2 \/ y = 3 \/ y = 4) as Hcases by lia.
  destruct Hcases as [-> | [-> | [-> | [-> | ->]]]]; try contradiction; reflexivity.
Qed.

Lemma proof_of_rps_win_return_wit_5 : rps_win_return_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_rps_win_return_wit_5_split_goal_1.
Qed.

Lemma proof_of_rps_win_return_wit_6_split_goal_1 : rps_win_return_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(unfold RPSPoint; reflexivity).
Qed.

Lemma proof_of_rps_win_return_wit_6 : rps_win_return_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_rps_win_return_wit_6_split_goal_1.
Qed.

Lemma proof_of_rps_win_return_wit_7_split_goal_1 : rps_win_return_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(unfold RPSPoint; reflexivity).
Qed.

Lemma proof_of_rps_win_return_wit_7 : rps_win_return_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_rps_win_return_wit_7_split_goal_1.
Qed.

Lemma proof_of_rps_win_return_wit_8_split_goal_1 : rps_win_return_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(unfold RPSPoint; reflexivity).
Qed.

Lemma proof_of_rps_win_return_wit_8 : rps_win_return_wit_8.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_rps_win_return_wit_8_split_goal_1.
Qed.

Lemma proof_of_rps_win_return_wit_9_split_goal_1 : rps_win_return_wit_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(unfold RPSPoint; reflexivity).
Qed.

Lemma proof_of_rps_win_return_wit_9 : rps_win_return_wit_9.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_rps_win_return_wit_9_split_goal_1.
Qed.

Lemma proof_of_rps_win_return_wit_10_split_goal_1 : rps_win_return_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(unfold RPSPoint; reflexivity).
Qed.

Lemma proof_of_rps_win_return_wit_10 : rps_win_return_wit_10.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_rps_win_return_wit_10_split_goal_1.
Qed.

Lemma proof_of_rps_win_return_wit_11_split_goal_1 : rps_win_return_wit_11_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_rps_win_return_wit_11 : rps_win_return_wit_11.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_rps_win_return_wit_11_split_goal_1.
Qed.

Lemma proof_of_rps_win_return_wit_12_split_goal_1 : rps_win_return_wit_12_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_rps_win_return_wit_12 : rps_win_return_wit_12.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_rps_win_return_wit_12_split_goal_1.
Qed.

Lemma proof_of_rps_win_return_wit_13_split_goal_1 : rps_win_return_wit_13_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_rps_win_return_wit_13 : rps_win_return_wit_13.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_rps_win_return_wit_13_split_goal_1.
Qed.

Lemma proof_of_rps_win_return_wit_14_split_goal_1 : rps_win_return_wit_14_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_rps_win_return_wit_14 : rps_win_return_wit_14.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_rps_win_return_wit_14_split_goal_1.
Qed.

Lemma proof_of_rps_win_return_wit_15_split_goal_1 : rps_win_return_wit_15_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_rps_win_return_wit_15 : rps_win_return_wit_15.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_rps_win_return_wit_15_split_goal_1.
Qed.

Lemma proof_of_rps_entail_wit_1_split_goal_1 : rps_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite periodic_score_zero__initialization. lia.
Qed.

Lemma proof_of_rps_entail_wit_1_split_goal_2 : rps_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite periodic_score_zero__initialization. lia.
Qed.

Lemma proof_of_rps_entail_wit_1_split_goal_3 : rps_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite periodic_score_zero__initialization. lia.
Qed.

Lemma proof_of_rps_entail_wit_1_split_goal_4 : rps_entail_wit_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite periodic_score_zero__initialization. lia.
Qed.

Lemma proof_of_rps_entail_wit_1_split_goal_5 : rps_entail_wit_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold RPSPre in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  rewrite Z.rem_0_l by lia. lia.
Qed.

Lemma proof_of_rps_entail_wit_1_split_goal_6 : rps_entail_wit_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold RPSPre in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  rewrite Z.rem_0_l by lia. lia.
Qed.

Lemma proof_of_rps_entail_wit_1_split_goal_7 : rps_entail_wit_1_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold RPSPre in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  rewrite Z.rem_0_l by lia. lia.
Qed.

Lemma proof_of_rps_entail_wit_1_split_goal_8 : rps_entail_wit_1_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold RPSPre in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  rewrite Z.rem_0_l by lia. lia.
Qed.

Lemma proof_of_rps_entail_wit_1_split_goal_9 : rps_entail_wit_1_split_goal_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold RPSPre in *. intuition lia.
Qed.

Lemma proof_of_rps_entail_wit_1_split_goal_10 : rps_entail_wit_1_split_goal_10.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold RPSPre in *. intuition lia.
Qed.

Lemma proof_of_rps_entail_wit_1_split_goal_11 : rps_entail_wit_1_split_goal_11.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold RPSPre in *. intuition lia.
Qed.

Lemma proof_of_rps_entail_wit_1_split_goal_12 : rps_entail_wit_1_split_goal_12.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold RPSPre in *. intuition lia.
Qed.

Lemma proof_of_rps_entail_wit_1_split_goal_13 : rps_entail_wit_1_split_goal_13.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold RPSPre in *. intuition lia.
Qed.

Lemma proof_of_rps_entail_wit_1_split_goal_14 : rps_entail_wit_1_split_goal_14.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold RPSPre in *. intuition lia.
Qed.

Lemma proof_of_rps_entail_wit_1_split_goal_15 : rps_entail_wit_1_split_goal_15.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold RPSPre in *. intuition lia.
Qed.

Lemma proof_of_rps_entail_wit_1_split_goal_16 : rps_entail_wit_1_split_goal_16.
Proof.
  LLM_pre_process ltac:(rewrite periodic_score_zero__initialization; reflexivity).
Qed.

Lemma proof_of_rps_entail_wit_1_split_goal_17 : rps_entail_wit_1_split_goal_17.
Proof.
  LLM_pre_process ltac:(rewrite periodic_score_zero__initialization; reflexivity).
Qed.

Lemma proof_of_rps_entail_wit_1_split_goal_18 : rps_entail_wit_1_split_goal_18.
Proof.
  LLM_pre_process ltac:(rewrite periodic_score_zero__initialization; reflexivity).
Qed.

Lemma proof_of_rps_entail_wit_1_split_goal_19 : rps_entail_wit_1_split_goal_19.
Proof.
  LLM_pre_process ltac:(rewrite periodic_score_zero__initialization; reflexivity).
Qed.

Lemma proof_of_rps_entail_wit_1_split_goal_20 : rps_entail_wit_1_split_goal_20.
Proof.
  LLM_pre_process ltac:(rewrite periodic_score_zero__initialization; reflexivity).
Qed.

Lemma proof_of_rps_entail_wit_1_split_goal_21 : rps_entail_wit_1_split_goal_21.
Proof.
  LLM_pre_process ltac:(rewrite periodic_score_zero__initialization; reflexivity).
Qed.

Lemma proof_of_rps_entail_wit_1 : rps_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_rps_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_rps_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_rps_entail_wit_1_split_goal_3.
  - Goal_apply proof_of_rps_entail_wit_1_split_goal_4.
  - Goal_apply proof_of_rps_entail_wit_1_split_goal_5.
  - Goal_apply proof_of_rps_entail_wit_1_split_goal_6.
  - Goal_apply proof_of_rps_entail_wit_1_split_goal_7.
  - Goal_apply proof_of_rps_entail_wit_1_split_goal_8.
  - Goal_apply proof_of_rps_entail_wit_1_split_goal_9.
  - Goal_apply proof_of_rps_entail_wit_1_split_goal_10.
  - Goal_apply proof_of_rps_entail_wit_1_split_goal_11.
  - Goal_apply proof_of_rps_entail_wit_1_split_goal_12.
  - Goal_apply proof_of_rps_entail_wit_1_split_goal_13.
  - Goal_apply proof_of_rps_entail_wit_1_split_goal_14.
  - Goal_apply proof_of_rps_entail_wit_1_split_goal_15.
  - Goal_apply proof_of_rps_entail_wit_1_split_goal_16.
  - Goal_apply proof_of_rps_entail_wit_1_split_goal_17.
  - Goal_apply proof_of_rps_entail_wit_1_split_goal_18.
  - Goal_apply proof_of_rps_entail_wit_1_split_goal_19.
  - Goal_apply proof_of_rps_entail_wit_1_split_goal_20.
  - Goal_apply proof_of_rps_entail_wit_1_split_goal_21.
Qed.

Lemma proof_of_rps_entail_wit_2_split_goal_1 : rps_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Z.rem_mod_nonneg in * by lia.
  rewrite periodic_score_step__score_transition by lia.
  rewrite PreH1, PreH2. lia.
Qed.

Lemma proof_of_rps_entail_wit_2_split_goal_2 : rps_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Z.rem_mod_nonneg in * by lia.
  rewrite periodic_score_step__score_transition by lia.
  rewrite PreH1, PreH2. lia.
Qed.

Lemma proof_of_rps_entail_wit_2_split_goal_3 : rps_entail_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Z.rem_mod_nonneg in * by lia.
  rewrite periodic_score_step__score_transition by lia.
  rewrite PreH1, PreH2. lia.
Qed.

Lemma proof_of_rps_entail_wit_2_split_goal_4 : rps_entail_wit_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Z.rem_mod_nonneg in * by lia.
  rewrite periodic_score_step__score_transition by lia.
  rewrite PreH1, PreH2. lia.
Qed.

Lemma proof_of_rps_entail_wit_2_split_goal_5 : rps_entail_wit_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Z.rem_mod_nonneg in * by lia.
  pose proof (Z.mod_pos_bound (t + 1) nb ltac:(lia)). lia.
Qed.

Lemma proof_of_rps_entail_wit_2_split_goal_6 : rps_entail_wit_2_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Z.rem_mod_nonneg in * by lia.
  pose proof (Z.mod_pos_bound (t + 1) nb ltac:(lia)). lia.
Qed.

Lemma proof_of_rps_entail_wit_2_split_goal_7 : rps_entail_wit_2_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Z.rem_mod_nonneg in * by lia.
  pose proof (Z.mod_pos_bound (t + 1) na ltac:(lia)). lia.
Qed.

Lemma proof_of_rps_entail_wit_2_split_goal_8 : rps_entail_wit_2_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Z.rem_mod_nonneg in * by lia.
  pose proof (Z.mod_pos_bound (t + 1) na ltac:(lia)). lia.
Qed.

Lemma proof_of_rps_entail_wit_2_split_goal_9 : rps_entail_wit_2_split_goal_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Z.rem_mod_nonneg in * by lia.
  rewrite periodic_score_step__score_transition by lia.
  rewrite PreH1, PreH2. lia.
Qed.

Lemma proof_of_rps_entail_wit_2_split_goal_10 : rps_entail_wit_2_split_goal_10.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Z.rem_mod_nonneg in * by lia.
  rewrite periodic_score_step__score_transition by lia.
  rewrite PreH1, PreH2. lia.
Qed.

Lemma proof_of_rps_entail_wit_2_split_goal_11 : rps_entail_wit_2_split_goal_11.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Z.rem_mod_nonneg in * by lia.
  rewrite periodic_score_step__score_transition by lia.
  rewrite PreH1, PreH2. lia.
Qed.

Lemma proof_of_rps_entail_wit_2_split_goal_12 : rps_entail_wit_2_split_goal_12.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Z.rem_mod_nonneg in * by lia.
  rewrite periodic_score_step__score_transition by lia.
  rewrite PreH1, PreH2. lia.
Qed.

Lemma proof_of_rps_entail_wit_2_split_goal_13 : rps_entail_wit_2_split_goal_13.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Z.rem_mod_nonneg in * by lia.
  rewrite periodic_score_step__score_transition by lia.
  rewrite PreH1, PreH2. lia.
Qed.

Lemma proof_of_rps_entail_wit_2_split_goal_14 : rps_entail_wit_2_split_goal_14.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Z.rem_mod_nonneg in * by lia.
  rewrite periodic_score_step__score_transition by lia.
  rewrite PreH1, PreH2. lia.
Qed.

Lemma proof_of_rps_entail_wit_2 : rps_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_rps_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_rps_entail_wit_2_split_goal_2.
  - Goal_apply proof_of_rps_entail_wit_2_split_goal_3.
  - Goal_apply proof_of_rps_entail_wit_2_split_goal_4.
  - Goal_apply proof_of_rps_entail_wit_2_split_goal_5.
  - Goal_apply proof_of_rps_entail_wit_2_split_goal_6.
  - Goal_apply proof_of_rps_entail_wit_2_split_goal_7.
  - Goal_apply proof_of_rps_entail_wit_2_split_goal_8.
  - Goal_apply proof_of_rps_entail_wit_2_split_goal_9.
  - Goal_apply proof_of_rps_entail_wit_2_split_goal_10.
  - Goal_apply proof_of_rps_entail_wit_2_split_goal_11.
  - Goal_apply proof_of_rps_entail_wit_2_split_goal_12.
  - Goal_apply proof_of_rps_entail_wit_2_split_goal_13.
  - Goal_apply proof_of_rps_entail_wit_2_split_goal_14.
Qed.

Lemma proof_of_rps_return_wit_1_split_goal_1 : rps_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (t = n) by lia.
  subst t.
  unfold RPSSpec.
  split; assumption.
Qed.

Lemma proof_of_rps_return_wit_1 : rps_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_rps_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_rps_partial_solve_wit_3_pure_split_goal_1 : rps_partial_solve_wit_3_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (IntArray.full_length a na la).
  Intros_p Hlen.
  dump_pre_spatial.
  assert (Hlength : Zlength la = na)
    by (rewrite Zlength_correct; exact Hlen).
  unfold RPSPre in PreH36.
  destruct PreH36 as [Hn [Ha [Hb [Hfa Hfb]]]].
  pose proof (ZRange.Forall_Znth_Zlength (fun x : Z => 0 <= x <= 4)
    la 0 (t % (na)) Hfa ltac:(lia)) as Hrange.
  exact (proj1 Hrange).
Qed.

Lemma proof_of_rps_partial_solve_wit_3_pure_split_goal_2 : rps_partial_solve_wit_3_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (IntArray.full_length a na la).
  Intros_p Hlen.
  dump_pre_spatial.
  assert (Hlength : Zlength la = na)
    by (rewrite Zlength_correct; exact Hlen).
  unfold RPSPre in PreH36.
  destruct PreH36 as [Hn [Ha [Hb [Hfa Hfb]]]].
  pose proof (ZRange.Forall_Znth_Zlength (fun x : Z => 0 <= x <= 4)
    la 0 (t % (na)) Hfa ltac:(lia)) as Hrange.
  exact (proj2 Hrange).
Qed.

Lemma proof_of_rps_partial_solve_wit_3_pure_split_goal_3 : rps_partial_solve_wit_3_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (IntArray.full_length b nb lb).
  Intros_p Hlen.
  dump_pre_spatial.
  assert (Hlength : Zlength lb = nb)
    by (rewrite Zlength_correct; exact Hlen).
  unfold RPSPre in PreH36.
  destruct PreH36 as [Hn [Ha [Hb [Hfa Hfb]]]].
  pose proof (ZRange.Forall_Znth_Zlength (fun x : Z => 0 <= x <= 4)
    lb 0 (t % (nb)) Hfb ltac:(lia)) as Hrange.
  exact (proj1 Hrange).
Qed.

Lemma proof_of_rps_partial_solve_wit_3_pure_split_goal_4 : rps_partial_solve_wit_3_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (IntArray.full_length b nb lb).
  Intros_p Hlen.
  dump_pre_spatial.
  assert (Hlength : Zlength lb = nb)
    by (rewrite Zlength_correct; exact Hlen).
  unfold RPSPre in PreH36.
  destruct PreH36 as [Hn [Ha [Hb [Hfa Hfb]]]].
  pose proof (ZRange.Forall_Znth_Zlength (fun x : Z => 0 <= x <= 4)
    lb 0 (t % (nb)) Hfb ltac:(lia)) as Hrange.
  exact (proj2 Hrange).
Qed.

Lemma proof_of_rps_partial_solve_wit_3_pure : rps_partial_solve_wit_3_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_rps_partial_solve_wit_3_pure_split_goal_1.
  - Goal_apply proof_of_rps_partial_solve_wit_3_pure_split_goal_2.
  - Goal_apply proof_of_rps_partial_solve_wit_3_pure_split_goal_3.
  - Goal_apply proof_of_rps_partial_solve_wit_3_pure_split_goal_4.
Qed.

Lemma proof_of_rps_partial_solve_wit_4_pure_split_goal_1 : rps_partial_solve_wit_4_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (IntArray.full_length b nb lb).
  Intros_p Hlen.
  dump_pre_spatial.
  assert (Hlength : Zlength lb = nb)
    by (rewrite Zlength_correct; exact Hlen).
  unfold RPSPre in PreH41.
  destruct PreH41 as [Hn [Ha [Hb [Hfa Hfb]]]].
  pose proof (ZRange.Forall_Znth_Zlength (fun x : Z => 0 <= x <= 4)
    lb 0 (t % (nb)) Hfb ltac:(lia)) as Hrange.
  exact (proj1 Hrange).
Qed.

Lemma proof_of_rps_partial_solve_wit_4_pure_split_goal_2 : rps_partial_solve_wit_4_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (IntArray.full_length b nb lb).
  Intros_p Hlen.
  dump_pre_spatial.
  assert (Hlength : Zlength lb = nb)
    by (rewrite Zlength_correct; exact Hlen).
  unfold RPSPre in PreH41.
  destruct PreH41 as [Hn [Ha [Hb [Hfa Hfb]]]].
  pose proof (ZRange.Forall_Znth_Zlength (fun x : Z => 0 <= x <= 4)
    lb 0 (t % (nb)) Hfb ltac:(lia)) as Hrange.
  exact (proj2 Hrange).
Qed.

Lemma proof_of_rps_partial_solve_wit_4_pure_split_goal_3 : rps_partial_solve_wit_4_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (IntArray.full_length a na la).
  Intros_p Hlen.
  dump_pre_spatial.
  assert (Hlength : Zlength la = na)
    by (rewrite Zlength_correct; exact Hlen).
  unfold RPSPre in PreH41.
  destruct PreH41 as [Hn [Ha [Hb [Hfa Hfb]]]].
  pose proof (ZRange.Forall_Znth_Zlength (fun x : Z => 0 <= x <= 4)
    la 0 (t % (na)) Hfa ltac:(lia)) as Hrange.
  exact (proj1 Hrange).
Qed.

Lemma proof_of_rps_partial_solve_wit_4_pure_split_goal_4 : rps_partial_solve_wit_4_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (IntArray.full_length a na la).
  Intros_p Hlen.
  dump_pre_spatial.
  assert (Hlength : Zlength la = na)
    by (rewrite Zlength_correct; exact Hlen).
  unfold RPSPre in PreH41.
  destruct PreH41 as [Hn [Ha [Hb [Hfa Hfb]]]].
  pose proof (ZRange.Forall_Znth_Zlength (fun x : Z => 0 <= x <= 4)
    la 0 (t % (na)) Hfa ltac:(lia)) as Hrange.
  exact (proj2 Hrange).
Qed.

Lemma proof_of_rps_partial_solve_wit_4_pure : rps_partial_solve_wit_4_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_rps_partial_solve_wit_4_pure_split_goal_1.
  - Goal_apply proof_of_rps_partial_solve_wit_4_pure_split_goal_2.
  - Goal_apply proof_of_rps_partial_solve_wit_4_pure_split_goal_3.
  - Goal_apply proof_of_rps_partial_solve_wit_4_pure_split_goal_4.
Qed.
