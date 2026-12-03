From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P044_837C_two_seals_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P044_837C_two_seals_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_lib.
Local Open Scope sac.

Lemma proof_of_fits_return_wit_1_split_goal_1 : fits_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold FitsDims, TwoFit in *.
  cbn in *.
  repeat rewrite Z.max_lub_iff in *.
  intuition lia.
Qed.

Lemma proof_of_fits_return_wit_1 : fits_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_fits_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_fits_return_wit_2_split_goal_1 : fits_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold FitsDims, TwoFit in *.
  cbn in *.
  repeat rewrite Z.max_lub_iff in *.
  intuition lia.
Qed.

Lemma proof_of_fits_return_wit_2 : fits_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_fits_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_fits_return_wit_3_split_goal_1 : fits_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold FitsDims, TwoFit in *.
  cbn in *.
  repeat rewrite Z.max_lub_iff in *.
  intuition lia.
Qed.

Lemma proof_of_fits_return_wit_3 : fits_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_fits_return_wit_3_split_goal_1.
Qed.

Lemma proof_of_fits_return_wit_4_split_goal_1 : fits_return_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold FitsDims, TwoFit in *.
  cbn in *.
  repeat rewrite Z.max_lub_iff in *.
  intuition lia.
Qed.

Lemma proof_of_fits_return_wit_4 : fits_return_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_fits_return_wit_4_split_goal_1.
Qed.

Lemma proof_of_fits_return_wit_5_split_goal_1 : fits_return_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold FitsDims, TwoFit in *.
  cbn in *.
  repeat rewrite Z.max_lub_iff in *.
  intuition lia.
Qed.

Lemma proof_of_fits_return_wit_5 : fits_return_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_fits_return_wit_5_split_goal_1.
Qed.

Lemma proof_of_fits_return_wit_6_split_goal_1 : fits_return_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold FitsDims, TwoFit; cbn.
  right.
  rewrite Z.max_r by lia.
  split; lia.
Qed.

Lemma proof_of_fits_return_wit_6 : fits_return_wit_6.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_fits_return_wit_6_split_goal_1.
Qed.

Lemma proof_of_fits_return_wit_7_split_goal_1 : fits_return_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold FitsDims, TwoFit; cbn.
  right.
  rewrite Z.max_l by lia.
  split; lia.
Qed.

Lemma proof_of_fits_return_wit_7 : fits_return_wit_7.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_fits_return_wit_7_split_goal_1.
Qed.

Lemma proof_of_fits_return_wit_8_split_goal_1 : fits_return_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold FitsDims, TwoFit; cbn.
  left.
  rewrite Z.max_r by lia.
  split; lia.
Qed.

Lemma proof_of_fits_return_wit_8 : fits_return_wit_8.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_fits_return_wit_8_split_goal_1.
Qed.

Lemma proof_of_fits_return_wit_9_split_goal_1 : fits_return_wit_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold FitsDims, TwoFit; cbn.
  left.
  rewrite Z.max_l by lia.
  split; lia.
Qed.

Lemma proof_of_fits_return_wit_9 : fits_return_wit_9.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_fits_return_wit_9_split_goal_1.
Qed.

Lemma proof_of_solver_safety_wit_23_split_goal_1 : solver_safety_wit_23_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH19 i ltac:(lia)) as Hi.
  pose proof (PreH19 j ltac:(lia)) as Hj.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_23_split_goal_2 : solver_safety_wit_23_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH19 i ltac:(lia)) as Hi.
  pose proof (PreH19 j ltac:(lia)) as Hj.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_23 : solver_safety_wit_23.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_23_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_23_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_24_split_goal_1 : solver_safety_wit_24_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH19 i ltac:(lia)) as Hi.
  pose proof (PreH19 j ltac:(lia)) as Hj.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_24_split_goal_2 : solver_safety_wit_24_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH19 i ltac:(lia)) as Hi.
  pose proof (PreH19 j ltac:(lia)) as Hj.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_24 : solver_safety_wit_24.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_24_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_24_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_25_split_goal_1 : solver_safety_wit_25_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH19 i ltac:(lia)) as Hi.
  pose proof (PreH19 j ltac:(lia)) as Hj.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_25_split_goal_2 : solver_safety_wit_25_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH19 i ltac:(lia)) as Hi.
  pose proof (PreH19 j ltac:(lia)) as Hj.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_25 : solver_safety_wit_25.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_25_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_25_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_26_split_goal_1 : solver_safety_wit_26_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH19 i ltac:(lia)) as Hi.
  pose proof (PreH19 j ltac:(lia)) as Hj.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_26_split_goal_2 : solver_safety_wit_26_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH19 i ltac:(lia)) as Hi.
  pose proof (PreH19 j ltac:(lia)) as Hj.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_26 : solver_safety_wit_26.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_26_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_26_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_27_split_goal_1 : solver_safety_wit_27_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH19 i ltac:(lia)) as Hi.
  pose proof (PreH19 j ltac:(lia)) as Hj.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_27_split_goal_2 : solver_safety_wit_27_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH19 i ltac:(lia)) as Hi.
  pose proof (PreH19 j ltac:(lia)) as Hj.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_27 : solver_safety_wit_27.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_27_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_27_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_28_split_goal_1 : solver_safety_wit_28_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH19 i ltac:(lia)) as Hi.
  pose proof (PreH19 j ltac:(lia)) as Hj.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_28_split_goal_2 : solver_safety_wit_28_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH19 i ltac:(lia)) as Hi.
  pose proof (PreH19 j ltac:(lia)) as Hj.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_28 : solver_safety_wit_28.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_28_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_28_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_29_split_goal_1 : solver_safety_wit_29_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | Hbounds : forall k : Z, 0 <= k < ?n -> _ |- _ =>
      pose proof (Hbounds i ltac:(lia)) as Hi;
      pose proof (Hbounds j ltac:(lia)) as Hj
  end.
  repeat match goal with
  | Hparts : _ /\ _ |- _ => destruct Hparts
  end.
  dump_pre_spatial.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_29_split_goal_2 : solver_safety_wit_29_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | Hbounds : forall k : Z, 0 <= k < ?n -> _ |- _ =>
      pose proof (Hbounds i ltac:(lia)) as Hi;
      pose proof (Hbounds j ltac:(lia)) as Hj
  end.
  repeat match goal with
  | Hparts : _ /\ _ |- _ => destruct Hparts
  end.
  dump_pre_spatial.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_29 : solver_safety_wit_29.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_29_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_29_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_30_split_goal_1 : solver_safety_wit_30_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | Hbounds : forall k : Z, 0 <= k < ?n -> _ |- _ =>
      pose proof (Hbounds i ltac:(lia)) as Hi;
      pose proof (Hbounds j ltac:(lia)) as Hj
  end.
  repeat match goal with
  | Hparts : _ /\ _ |- _ => destruct Hparts
  end.
  dump_pre_spatial.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_30_split_goal_2 : solver_safety_wit_30_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | Hbounds : forall k : Z, 0 <= k < ?n -> _ |- _ =>
      pose proof (Hbounds i ltac:(lia)) as Hi;
      pose proof (Hbounds j ltac:(lia)) as Hj
  end.
  repeat match goal with
  | Hparts : _ /\ _ |- _ => destruct Hparts
  end.
  dump_pre_spatial.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_30 : solver_safety_wit_30.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_30_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_30_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_31_split_goal_1 : solver_safety_wit_31_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | Hbounds : forall k : Z, 0 <= k < ?n -> _ |- _ =>
      pose proof (Hbounds i ltac:(lia)) as Hi;
      pose proof (Hbounds j ltac:(lia)) as Hj
  end.
  repeat match goal with
  | Hparts : _ /\ _ |- _ => destruct Hparts
  end.
  dump_pre_spatial.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_31_split_goal_2 : solver_safety_wit_31_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | Hbounds : forall k : Z, 0 <= k < ?n -> _ |- _ =>
      pose proof (Hbounds i ltac:(lia)) as Hi;
      pose proof (Hbounds j ltac:(lia)) as Hj
  end.
  repeat match goal with
  | Hparts : _ /\ _ |- _ => destruct Hparts
  end.
  dump_pre_spatial.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_31 : solver_safety_wit_31.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_31_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_31_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_32_split_goal_1 : solver_safety_wit_32_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | Hbounds : forall k : Z, 0 <= k < ?n -> _ |- _ =>
      pose proof (Hbounds i ltac:(lia)) as Hi;
      pose proof (Hbounds j ltac:(lia)) as Hj
  end.
  repeat match goal with
  | Hparts : _ /\ _ |- _ => destruct Hparts
  end.
  dump_pre_spatial.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_32_split_goal_2 : solver_safety_wit_32_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | Hbounds : forall k : Z, 0 <= k < ?n -> _ |- _ =>
      pose proof (Hbounds i ltac:(lia)) as Hi;
      pose proof (Hbounds j ltac:(lia)) as Hj
  end.
  repeat match goal with
  | Hparts : _ /\ _ |- _ => destruct Hparts
  end.
  dump_pre_spatial.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_32 : solver_safety_wit_32.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_32_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_32_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_33_split_goal_1 : solver_safety_wit_33_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | Hbounds : forall k : Z, 0 <= k < ?n -> _ |- _ =>
      pose proof (Hbounds i ltac:(lia)) as Hi;
      pose proof (Hbounds j ltac:(lia)) as Hj
  end.
  repeat match goal with
  | Hparts : _ /\ _ |- _ => destruct Hparts
  end.
  dump_pre_spatial.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_33_split_goal_2 : solver_safety_wit_33_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | Hbounds : forall k : Z, 0 <= k < ?n -> _ |- _ =>
      pose proof (Hbounds i ltac:(lia)) as Hi;
      pose proof (Hbounds j ltac:(lia)) as Hj
  end.
  repeat match goal with
  | Hparts : _ /\ _ |- _ => destruct Hparts
  end.
  dump_pre_spatial.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_33 : solver_safety_wit_33.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_33_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_33_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_34_split_goal_1 : solver_safety_wit_34_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | Hbounds : forall k : Z, 0 <= k < ?n -> _ |- _ =>
      pose proof (Hbounds i ltac:(lia)) as Hi;
      pose proof (Hbounds j ltac:(lia)) as Hj
  end.
  repeat match goal with
  | Hparts : _ /\ _ |- _ => destruct Hparts
  end.
  dump_pre_spatial.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_34_split_goal_2 : solver_safety_wit_34_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | Hbounds : forall k : Z, 0 <= k < ?n -> _ |- _ =>
      pose proof (Hbounds i ltac:(lia)) as Hi;
      pose proof (Hbounds j ltac:(lia)) as Hj
  end.
  repeat match goal with
  | Hparts : _ /\ _ |- _ => destruct Hparts
  end.
  dump_pre_spatial.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_34 : solver_safety_wit_34.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_34_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_34_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_1_split_goal_1 : solver_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply best_before_initial__invariant_init.
Qed.

Lemma proof_of_solver_entail_wit_1_split_goal_2 : solver_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  firstorder.
Qed.

Lemma proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_1_split_goal_2.
Qed.



Lemma proof_of_solver_entail_wit_7_split_goal_1 : solver_entail_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (j = n) by lia.
  subst j.
  eapply best_before_finish_j__loop_transitions; eassumption.
Qed.



Lemma proof_of_solver_entail_wit_7 : solver_entail_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_7_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_8_split_goal_1 : solver_entail_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (ri = 2) by lia.
  subst ri.
  apply best_before_finish_ri__loop_transitions.
  exact PreH21.
Qed.



Lemma proof_of_solver_entail_wit_8 : solver_entail_wit_8.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_8_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_9_split_goal_1 : solver_entail_wit_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (rj = 2) by lia.
  subst rj.
  apply best_before_finish_rj__loop_transitions.
  exact PreH23.
Qed.



Lemma proof_of_solver_entail_wit_9 : solver_entail_wit_9.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_9_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_10_1_split_goal_1 : solver_entail_wit_10_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (ri = 1) by lia.
  assert (rj = 1) by lia.
  subst ri rj.
  eapply best_before_take_current__choice_improve.
  - exact PreH30.
  - pose proof (PreH20 i ltac:(lia)) as Hi.
    pose proof (PreH20 j ltac:(lia)) as Hj.
    rewrite (Znth_indep seals i inhabitant (0, 0)) in * by lia.
    rewrite (Znth_indep seals j inhabitant (0, 0)) in * by lia.
    destruct Hi as [[[[[Hxi_lo Hxi_hi] Hyi_lo] Hyi_hi] Hxi] Hyi].
    destruct Hj as [[[[[Hxj_lo Hxj_hi] Hyj_lo] Hyj_hi] Hxj] Hyj].
    unfold SealChoice, rotate_seal.
    cbn.
    repeat split; try lia.
    + unfold FitsDims in PreH3.
      rewrite Hxi, Hyi, Hxj, Hyj in PreH3.
      rewrite PreH15, PreH16.
      exact PreH3.
  - lia.
Qed.

Lemma proof_of_solver_entail_wit_10_1_split_goal_2 : solver_entail_wit_10_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH20 i ltac:(lia)) as Hi.
  pose proof (PreH20 j ltac:(lia)) as Hj.
  rewrite (Znth_indep seals i inhabitant (0, 0)) in * by lia.
  rewrite (Znth_indep seals j inhabitant (0, 0)) in * by lia.
  destruct Hi as [[[[[Hxi_lo Hxi_hi] Hyi_lo] Hyi_hi] Hxi] Hyi].
  destruct Hj as [[[[[Hxj_lo Hxj_hi] Hyj_lo] Hyj_hi] Hxj] Hyj].
  rewrite Hxi, Hyi, Hxj, Hyj.
  nia.
Qed.

Lemma proof_of_solver_entail_wit_10_1 : solver_entail_wit_10_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_10_1_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_10_1_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_10_2_split_goal_1 : solver_entail_wit_10_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (ri = 1) by lia.
  assert (rj = 0) by lia.
  subst ri rj.
  eapply best_before_take_current__choice_improve.
  - exact PreH30.
  - pose proof (PreH20 i ltac:(lia)) as Hi.
    pose proof (PreH20 j ltac:(lia)) as Hj.
    rewrite (Znth_indep seals i inhabitant (0, 0)) in * by lia.
    rewrite (Znth_indep seals j inhabitant (0, 0)) in * by lia.
    destruct Hi as [[[[[Hxi_lo Hxi_hi] Hyi_lo] Hyi_hi] Hxi] Hyi].
    destruct Hj as [[[[[Hxj_lo Hxj_hi] Hyj_lo] Hyj_hi] Hxj] Hyj].
    unfold SealChoice, rotate_seal.
    cbn.
    repeat split; try lia.
    unfold FitsDims in PreH3.
    rewrite Hxi, Hyi, Hxj, Hyj in PreH3.
    rewrite PreH15, PreH16.
    exact PreH3.
  - lia.
Qed.

Lemma proof_of_solver_entail_wit_10_2_split_goal_2 : solver_entail_wit_10_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH20 i ltac:(lia)) as Hi.
  pose proof (PreH20 j ltac:(lia)) as Hj.
  rewrite (Znth_indep seals i inhabitant (0, 0)) in * by lia.
  rewrite (Znth_indep seals j inhabitant (0, 0)) in * by lia.
  destruct Hi as [[[[[Hxi_lo Hxi_hi] Hyi_lo] Hyi_hi] Hxi] Hyi].
  destruct Hj as [[[[[Hxj_lo Hxj_hi] Hyj_lo] Hyj_hi] Hxj] Hyj].
  rewrite Hxi, Hyi, Hxj, Hyj.
  nia.
Qed.

Lemma proof_of_solver_entail_wit_10_2 : solver_entail_wit_10_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_10_2_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_10_2_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_10_3_split_goal_1 : solver_entail_wit_10_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (ri = 0) by lia.
  assert (rj = 1) by lia.
  subst ri rj.
  eapply best_before_take_current__choice_improve.
  - exact PreH30.
  - pose proof (PreH20 i ltac:(lia)) as Hi.
    pose proof (PreH20 j ltac:(lia)) as Hj.
    rewrite (Znth_indep seals i inhabitant (0, 0)) in * by lia.
    rewrite (Znth_indep seals j inhabitant (0, 0)) in * by lia.
    destruct Hi as [[[[[Hxi_lo Hxi_hi] Hyi_lo] Hyi_hi] Hxi] Hyi].
    destruct Hj as [[[[[Hxj_lo Hxj_hi] Hyj_lo] Hyj_hi] Hxj] Hyj].
    unfold SealChoice, rotate_seal.
    cbn.
    repeat split; try lia.
    unfold FitsDims in PreH3.
    rewrite Hxi, Hyi, Hxj, Hyj in PreH3.
    rewrite PreH15, PreH16.
    exact PreH3.
  - lia.
Qed.

Lemma proof_of_solver_entail_wit_10_3_split_goal_2 : solver_entail_wit_10_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH20 i ltac:(lia)) as Hi.
  pose proof (PreH20 j ltac:(lia)) as Hj.
  rewrite (Znth_indep seals i inhabitant (0, 0)) in * by lia.
  rewrite (Znth_indep seals j inhabitant (0, 0)) in * by lia.
  destruct Hi as [[[[[Hxi_lo Hxi_hi] Hyi_lo] Hyi_hi] Hxi] Hyi].
  destruct Hj as [[[[[Hxj_lo Hxj_hi] Hyj_lo] Hyj_hi] Hxj] Hyj].
  rewrite Hxi, Hyi, Hxj, Hyj.
  nia.
Qed.

Lemma proof_of_solver_entail_wit_10_3 : solver_entail_wit_10_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_10_3_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_10_3_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_10_4_split_goal_1 : solver_entail_wit_10_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (ri = 0) by lia.
  assert (rj = 0) by lia.
  subst ri rj.
  eapply best_before_take_current__choice_improve.
  - exact PreH30.
  - pose proof (PreH20 i ltac:(lia)) as Hi.
    pose proof (PreH20 j ltac:(lia)) as Hj.
    rewrite (Znth_indep seals i inhabitant (0, 0)) in * by lia.
    rewrite (Znth_indep seals j inhabitant (0, 0)) in * by lia.
    destruct Hi as [[[[[Hxi_lo Hxi_hi] Hyi_lo] Hyi_hi] Hxi] Hyi].
    destruct Hj as [[[[[Hxj_lo Hxj_hi] Hyj_lo] Hyj_hi] Hxj] Hyj].
    unfold SealChoice, rotate_seal.
    cbn.
    repeat split; try lia.
    unfold FitsDims in PreH3.
    rewrite Hxi, Hyi, Hxj, Hyj in PreH3.
    rewrite PreH15, PreH16.
    exact PreH3.
  - lia.
Qed.

Lemma proof_of_solver_entail_wit_10_4_split_goal_2 : solver_entail_wit_10_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH20 i ltac:(lia)) as Hi.
  pose proof (PreH20 j ltac:(lia)) as Hj.
  rewrite (Znth_indep seals i inhabitant (0, 0)) in * by lia.
  rewrite (Znth_indep seals j inhabitant (0, 0)) in * by lia.
  destruct Hi as [[[[[Hxi_lo Hxi_hi] Hyi_lo] Hyi_hi] Hxi] Hyi].
  destruct Hj as [[[[[Hxj_lo Hxj_hi] Hyj_lo] Hyj_hi] Hxj] Hyj].
  rewrite Hxi, Hyi, Hxj, Hyj.
  nia.
Qed.

Lemma proof_of_solver_entail_wit_10_4 : solver_entail_wit_10_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_10_4_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_10_4_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_10_5_split_goal_1 : solver_entail_wit_10_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH20 i ltac:(lia)) as Hi.
  pose proof (PreH20 j ltac:(lia)) as Hj.
  rewrite (Znth_indep seals i inhabitant (0,0)) in Hi by lia.
  rewrite (Znth_indep seals j inhabitant (0,0)) in Hj by lia.
  destruct Hi as [[_ Hxi] Hyi].
  destruct Hj as [[_ Hxj] Hyj].
  assert (Hrot_i : rotate_seal (Znth i seals (0,0)) ri = (Znth i ys_spec 0, Znth i xs_spec 0)).
  { unfold rotate_seal. destruct (Z.eq_dec ri 0); try contradiction;
      destruct (Znth i seals (0,0)); cbn in *; congruence. }
  assert (Hrot_j : rotate_seal (Znth j seals (0,0)) rj = (Znth j ys_spec 0, Znth j xs_spec 0)).
  { unfold rotate_seal. destruct (Z.eq_dec rj 0); try contradiction;
      destruct (Znth j seals (0,0)); cbn in *; congruence. }
  eapply best_before_skip_dominated__choice_retain_fit with
    (area := (Znth i ys_spec 0) * (Znth i xs_spec 0) + (Znth j ys_spec 0) * (Znth j xs_spec 0)).
  - exact PreH30.
  - unfold SealChoice.
    split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
    rewrite Hrot_i, Hrot_j, PreH15, PreH16.
    split; [exact PreH3|reflexivity].
  - exact PreH1.
Qed.

Lemma proof_of_solver_entail_wit_10_5 : solver_entail_wit_10_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_entail_wit_10_5_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_10_6_split_goal_1 : solver_entail_wit_10_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst rj.
  pose proof (PreH20 i ltac:(lia)) as Hi.
  pose proof (PreH20 j ltac:(lia)) as Hj.
  rewrite (Znth_indep seals i inhabitant (0,0)) in Hi by lia.
  rewrite (Znth_indep seals j inhabitant (0,0)) in Hj by lia.
  destruct Hi as [[_ Hxi] Hyi].
  destruct Hj as [[_ Hxj] Hyj].
  assert (Hrot_i : rotate_seal (Znth i seals (0,0)) ri = (Znth i ys_spec 0, Znth i xs_spec 0)).
  { unfold rotate_seal. destruct (Z.eq_dec ri 0); try contradiction;
      destruct (Znth i seals (0,0)); cbn in *; congruence. }
  assert (Hrot_j : rotate_seal (Znth j seals (0,0)) 0 = (Znth j xs_spec 0, Znth j ys_spec 0)).
  { unfold rotate_seal. destruct (Z.eq_dec 0 0); try contradiction;
      destruct (Znth j seals (0,0)); cbn in *; congruence. }
  eapply best_before_skip_dominated__choice_retain_fit with
    (area := (Znth i ys_spec 0) * (Znth i xs_spec 0) + (Znth j xs_spec 0) * (Znth j ys_spec 0)).
  - exact PreH30.
  - unfold SealChoice.
    split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
    rewrite Hrot_i, Hrot_j, PreH15, PreH16.
    split; [exact PreH3|reflexivity].
  - exact PreH1.
Qed.

Lemma proof_of_solver_entail_wit_10_6 : solver_entail_wit_10_6.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_entail_wit_10_6_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_10_7_split_goal_1 : solver_entail_wit_10_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst ri.
  pose proof (PreH20 i ltac:(lia)) as Hi.
  pose proof (PreH20 j ltac:(lia)) as Hj.
  rewrite (Znth_indep seals i inhabitant (0,0)) in Hi by lia.
  rewrite (Znth_indep seals j inhabitant (0,0)) in Hj by lia.
  destruct Hi as [[_ Hxi] Hyi].
  destruct Hj as [[_ Hxj] Hyj].
  assert (Hrot_i : rotate_seal (Znth i seals (0,0)) 0 = (Znth i xs_spec 0, Znth i ys_spec 0)).
  { unfold rotate_seal. destruct (Z.eq_dec 0 0); try contradiction;
      destruct (Znth i seals (0,0)); cbn in *; congruence. }
  assert (Hrot_j : rotate_seal (Znth j seals (0,0)) rj = (Znth j ys_spec 0, Znth j xs_spec 0)).
  { unfold rotate_seal. destruct (Z.eq_dec rj 0); try contradiction;
      destruct (Znth j seals (0,0)); cbn in *; congruence. }
  eapply best_before_skip_dominated__choice_retain_fit with
    (area := (Znth i xs_spec 0) * (Znth i ys_spec 0) + (Znth j ys_spec 0) * (Znth j xs_spec 0)).
  - exact PreH30.
  - unfold SealChoice.
    split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
    rewrite Hrot_i, Hrot_j, PreH15, PreH16.
    split; [exact PreH3|reflexivity].
  - exact PreH1.
Qed.

Lemma proof_of_solver_entail_wit_10_7 : solver_entail_wit_10_7.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_entail_wit_10_7_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_10_8_split_goal_1 : solver_entail_wit_10_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst ri.
  subst rj.
  pose proof (PreH20 i ltac:(lia)) as Hi.
  pose proof (PreH20 j ltac:(lia)) as Hj.
  rewrite (Znth_indep seals i inhabitant (0,0)) in Hi by lia.
  rewrite (Znth_indep seals j inhabitant (0,0)) in Hj by lia.
  destruct Hi as [[_ Hxi] Hyi].
  destruct Hj as [[_ Hxj] Hyj].
  assert (Hrot_i : rotate_seal (Znth i seals (0,0)) 0 = (Znth i xs_spec 0, Znth i ys_spec 0)).
  { unfold rotate_seal. destruct (Z.eq_dec 0 0); try contradiction;
      destruct (Znth i seals (0,0)); cbn in *; congruence. }
  assert (Hrot_j : rotate_seal (Znth j seals (0,0)) 0 = (Znth j xs_spec 0, Znth j ys_spec 0)).
  { unfold rotate_seal. destruct (Z.eq_dec 0 0); try contradiction;
      destruct (Znth j seals (0,0)); cbn in *; congruence. }
  eapply best_before_skip_dominated__choice_retain_fit with
    (area := (Znth i xs_spec 0) * (Znth i ys_spec 0) + (Znth j xs_spec 0) * (Znth j ys_spec 0)).
  - exact PreH30.
  - unfold SealChoice.
    split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
    rewrite Hrot_i, Hrot_j, PreH15, PreH16.
    split; [exact PreH3|reflexivity].
  - exact PreH1.
Qed.

Lemma proof_of_solver_entail_wit_10_8 : solver_entail_wit_10_8.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_entail_wit_10_8_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_10_9_split_goal_1 : solver_entail_wit_10_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH19 i ltac:(lia)) as Hi.
  pose proof (PreH19 j ltac:(lia)) as Hj.
  rewrite (Znth_indep seals i inhabitant (0, 0)) in Hi by lia.
  rewrite (Znth_indep seals j inhabitant (0, 0)) in Hj by lia.
  destruct Hi as [[Hi_bounds Hxi] Hyi].
  destruct Hj as [[Hj_bounds Hxj] Hyj].
  eapply best_before_skip_invalid__choice_retain_invalid; [exact PreH29 |].
  intros area Hchoice.
  unfold SealChoice in Hchoice.
  destruct Hchoice as (_ & _ & _ & _ & Hfit & _).
  apply PreH2.
  unfold FitsDims, TwoFit in *.
  rewrite Hxi, Hyi, Hxj, Hyj, <- PreH14, <- PreH15.
  unfold rotate_seal in Hfit.
  repeat match type of Hfit with
  | context [Z.eq_dec ?r 0] => destruct (Z.eq_dec r 0); try contradiction
  end;
  cbn in *; exact Hfit.
Qed.

Lemma proof_of_solver_entail_wit_10_9 : solver_entail_wit_10_9.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_entail_wit_10_9_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_10_10_split_goal_1 : solver_entail_wit_10_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst rj.
  pose proof (PreH19 i ltac:(lia)) as Hi.
  pose proof (PreH19 j ltac:(lia)) as Hj.
  rewrite (Znth_indep seals i inhabitant (0, 0)) in Hi by lia.
  rewrite (Znth_indep seals j inhabitant (0, 0)) in Hj by lia.
  destruct Hi as [[Hi_bounds Hxi] Hyi].
  destruct Hj as [[Hj_bounds Hxj] Hyj].
  eapply best_before_skip_invalid__choice_retain_invalid; [exact PreH29 |].
  intros area Hchoice.
  unfold SealChoice in Hchoice.
  destruct Hchoice as (_ & _ & _ & _ & Hfit & _).
  apply PreH2.
  unfold FitsDims, TwoFit in *.
  rewrite Hxi, Hyi, Hxj, Hyj, <- PreH14, <- PreH15.
  unfold rotate_seal in Hfit.
  repeat match type of Hfit with
  | context [Z.eq_dec ?r 0] => destruct (Z.eq_dec r 0); try contradiction
  end;
  cbn in *; exact Hfit.
Qed.

Lemma proof_of_solver_entail_wit_10_10 : solver_entail_wit_10_10.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_entail_wit_10_10_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_10_11_split_goal_1 : solver_entail_wit_10_11_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst ri.
  pose proof (PreH19 i ltac:(lia)) as Hi.
  pose proof (PreH19 j ltac:(lia)) as Hj.
  rewrite (Znth_indep seals i inhabitant (0, 0)) in Hi by lia.
  rewrite (Znth_indep seals j inhabitant (0, 0)) in Hj by lia.
  destruct Hi as [[Hi_bounds Hxi] Hyi].
  destruct Hj as [[Hj_bounds Hxj] Hyj].
  eapply best_before_skip_invalid__choice_retain_invalid; [exact PreH29 |].
  intros area Hchoice.
  unfold SealChoice in Hchoice.
  destruct Hchoice as (_ & _ & _ & _ & Hfit & _).
  apply PreH2.
  unfold FitsDims, TwoFit in *.
  rewrite Hxi, Hyi, Hxj, Hyj, <- PreH14, <- PreH15.
  unfold rotate_seal in Hfit.
  repeat match type of Hfit with
  | context [Z.eq_dec ?r 0] => destruct (Z.eq_dec r 0); try contradiction
  end;
  cbn in *; exact Hfit.
Qed.

Lemma proof_of_solver_entail_wit_10_11 : solver_entail_wit_10_11.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_entail_wit_10_11_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_10_12_split_goal_1 : solver_entail_wit_10_12_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst rj.
  subst ri.
  pose proof (PreH19 i ltac:(lia)) as Hi.
  pose proof (PreH19 j ltac:(lia)) as Hj.
  rewrite (Znth_indep seals i inhabitant (0, 0)) in Hi by lia.
  rewrite (Znth_indep seals j inhabitant (0, 0)) in Hj by lia.
  destruct Hi as [[Hi_bounds Hxi] Hyi].
  destruct Hj as [[Hj_bounds Hxj] Hyj].
  eapply best_before_skip_invalid__choice_retain_invalid; [exact PreH29 |].
  intros area Hchoice.
  unfold SealChoice in Hchoice.
  destruct Hchoice as (_ & _ & _ & _ & Hfit & _).
  apply PreH2.
  unfold FitsDims, TwoFit in *.
  rewrite Hxi, Hyi, Hxj, Hyj, <- PreH14, <- PreH15.
  unfold rotate_seal in Hfit.
  repeat match type of Hfit with
  | context [Z.eq_dec ?r 0] => destruct (Z.eq_dec r 0); try contradiction
  end;
  cbn in *; exact Hfit.
Qed.

Lemma proof_of_solver_entail_wit_10_12 : solver_entail_wit_10_12.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_entail_wit_10_12_split_goal_1.
Qed.

Lemma proof_of_solver_return_wit_1_split_goal_1 : solver_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  specialize (PreH13 i_2 ltac:(lia)).
  tauto.
Qed.

Lemma proof_of_solver_return_wit_1_split_goal_2 : solver_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = n) by lia.
  subst i.
  eapply best_before_complete__final_result; eauto.
Qed.

Lemma proof_of_solver_return_wit_1 : solver_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_return_wit_1_split_goal_1.
  - Goal_apply proof_of_solver_return_wit_1_split_goal_2.
Qed.

