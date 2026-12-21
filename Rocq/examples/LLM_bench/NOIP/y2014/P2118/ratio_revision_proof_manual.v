From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2014.P2118 Require Import ratio_revision_goal.
From SimpleC.EE.LLM_bench.NOIP.y2014.P2118 Require Import ratio_revision_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2014.P2118.ratio_revision_lib.
Local Open Scope sac.

Lemma proof_of_gcd_return_wit_1_split_goal_1 : gcd_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst retval.
  rewrite (Z.gcd_comm y (Z.rem x y)).
  rewrite Z.gcd_rem by lia. apply Z.gcd_comm.
Qed.

Lemma proof_of_gcd_return_wit_1 : gcd_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_gcd_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_gcd_return_wit_2_split_goal_1 : gcd_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst retval.
  rewrite Z.gcd_0_r. reflexivity.
Qed.

Lemma proof_of_gcd_return_wit_2 : gcd_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_gcd_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_gcd_partial_solve_wit_2_pure_split_goal_1 : gcd_partial_solve_wit_2_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (Z.rem_bound_abs x y ltac:(lia)) as Hrem.
  apply Z.abs_lt in Hrem.
  destruct (Z_le_gt_dec 0 y).
  - rewrite Z.abs_eq in Hrem by lia.
    lia.
  - rewrite Z.abs_neq in Hrem by lia.
    lia.
Qed.

Lemma proof_of_gcd_partial_solve_wit_2_pure : gcd_partial_solve_wit_2_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_gcd_partial_solve_wit_2_pure_split_goal_1.
Qed.

Lemma proof_of_ratio_entail_wit_1_split_goal_1 : ratio_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  unfold RatioPrefixOptimal.
  split.
  - unfold RatioCandidate.
    repeat split; try lia.
    apply Z.gcd_1_r.
  - intros u v Hcand Hprefix.
    unfold RatioCandidate in Hcand.
    destruct Hcand as [[Hu _] [[Hv _] _]].
    destruct Hprefix as [Hprefix | [Heq Hprefix]]; lia.
Qed.

Lemma proof_of_ratio_entail_wit_1 : ratio_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_ratio_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_ratio_entail_wit_3_1_split_goal_1 : ratio_entail_wit_3_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold RatioPrefixOptimal in *.
  destruct PreH21 as [Hbest Hopt].
  split.
  - unfold RatioCandidate in *.
    repeat split; lia.
  - intros u v Hcandidate Hprefix.
    destruct (Z_lt_ge_dec v q) as [Hv | Hv].
    + eapply ratio_cross_le_trans__prefix_steps
        with (c := best_num) (d := best_den).
      * lia.
      * lia.
      * unfold RatioCandidate in Hcandidate. lia.
      * lia.
      * apply Hopt; [exact Hcandidate | tauto].
    + destruct Hprefix as [Hu | [Hu Hq]].
      * eapply ratio_cross_le_trans__prefix_steps
          with (c := best_num) (d := best_den).
        -- lia.
        -- lia.
        -- unfold RatioCandidate in Hcandidate. lia.
        -- lia.
        -- apply Hopt; [exact Hcandidate | tauto].
      * assert (v = q) by lia. subst u v. lia.
Qed.

Lemma proof_of_ratio_entail_wit_3_1 : ratio_entail_wit_3_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_ratio_entail_wit_3_1_split_goal_1.
Qed.

Lemma proof_of_ratio_entail_wit_3_2_split_goal_1 : ratio_entail_wit_3_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold RatioPrefixOptimal in *.
  destruct PreH21 as [Hbest Hopt].
  split; [exact Hbest |].
  intros u v Hcandidate Hprefix.
  destruct Hprefix as [Hu | [Hu Hq]].
  - apply Hopt; [exact Hcandidate | tauto].
  - destruct (Z_lt_ge_dec v q) as [Hv | Hv].
    + apply Hopt; [exact Hcandidate | tauto].
    + assert (v = q) by lia. subst u v. lia.
Qed.

Lemma proof_of_ratio_entail_wit_3_2 : ratio_entail_wit_3_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_ratio_entail_wit_3_2_split_goal_1.
Qed.

Lemma proof_of_ratio_entail_wit_3_3_split_goal_1 : ratio_entail_wit_3_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold RatioPrefixOptimal in *.
  destruct PreH20 as [Hbest Hopt].
  split; [exact Hbest |].
  intros u v Hcandidate Hprefix.
  destruct Hprefix as [Hu | [Hu Hq]].
  - apply Hopt; [exact Hcandidate | tauto].
  - destruct (Z_lt_ge_dec v q) as [Hv | Hv].
    + apply Hopt; [exact Hcandidate | tauto].
    + assert (v = q) by lia. subst u v.
      unfold RatioCandidate in Hcandidate. lia.
Qed.

Lemma proof_of_ratio_entail_wit_3_3 : ratio_entail_wit_3_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_ratio_entail_wit_3_3_split_goal_1.
Qed.

Lemma proof_of_ratio_entail_wit_3_4_split_goal_1 : ratio_entail_wit_3_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold RatioPrefixOptimal in *.
  destruct PreH18 as [Hbest Hopt].
  split; [exact Hbest |].
  intros u v Hcandidate Hprefix.
  destruct Hprefix as [Hu | [Hu Hq]].
  - apply Hopt; [exact Hcandidate | tauto].
  - destruct (Z_lt_ge_dec v q) as [Hv | Hv].
    + apply Hopt; [exact Hcandidate | tauto].
    + assert (v = q) by lia. subst u v.
      unfold RatioCandidate in Hcandidate. lia.
Qed.

Lemma proof_of_ratio_entail_wit_3_4 : ratio_entail_wit_3_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_ratio_entail_wit_3_4_split_goal_1.
Qed.

Lemma proof_of_ratio_entail_wit_4_split_goal_1 : ratio_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  unfold RatioPrefixOptimal in *.
  destruct PreH17 as [Hbest Hopt].
  split; [exact Hbest |].
  intros u v Hcand Hprefix.
  apply Hopt; [exact Hcand |].
  unfold RatioCandidate in Hcand.
  destruct Hcand as [[Hu Hul] [[Hv Hvl] _]].
  destruct Hprefix as [Hlt | [Heq Hlt]].
  - destruct (Z_lt_ge_dec u p).
    + left; lia.
    + right; split; lia.
  - lia.
Qed.

Lemma proof_of_ratio_entail_wit_4 : ratio_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_ratio_entail_wit_4_split_goal_1.
Qed.

Lemma proof_of_ratio_return_wit_1_split_goal_1 : ratio_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  unfold RatioSpec, MaxMin.min_value_of_subset, MaxMin.min_object_of_subset.
  exists (best_num, best_den).
  split.
  - split.
    + exact (proj1 PreH15).
    + intros [u v] Hcandidate.
      cbn in *.
      apply (proj2 PreH15 u v Hcandidate).
      left.
      change (RatioCandidate A B L0 u v) in Hcandidate.
      unfold RatioCandidate in Hcandidate.
      lia.
  - reflexivity.
Qed.

Lemma proof_of_ratio_return_wit_1 : ratio_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_ratio_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  unfold abs_return_wit_1. left. intros.
  apply _derivable1_andp_intros.
  - apply dump_spatial_left. symmetry. apply Z.abs_eq. lia.
  - entailer!.
Qed.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  unfold abs_return_wit_2. left. intros.
  apply _derivable1_andp_intros.
  - apply dump_spatial_left. symmetry. apply Z.abs_neq. lia.
  - entailer!.
Qed.
