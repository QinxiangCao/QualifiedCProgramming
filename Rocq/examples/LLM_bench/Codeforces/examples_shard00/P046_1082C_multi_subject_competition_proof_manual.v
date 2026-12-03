From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P046_1082C_multi_subject_competition_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P046_1082C_multi_subject_competition_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_lib.
Local Open Scope sac.

Lemma proof_of_solver_safety_wit_8_split_goal_1 : solver_safety_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  specialize (PreH15 j ltac:(lia)).
  specialize (PreH16 j ltac:(lia)).

  lia.
Qed.

Lemma proof_of_solver_safety_wit_8_split_goal_2 : solver_safety_wit_8_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  specialize (PreH15 j ltac:(lia)).
  specialize (PreH16 j ltac:(lia)).

  lia.
Qed.

Lemma proof_of_solver_safety_wit_8 : solver_safety_wit_8.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_8_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_8_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_16_split_goal_1 : solver_safety_wit_16_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  specialize (PreH16 j ltac:(lia)).
  specialize (PreH17 j ltac:(lia)).
  specialize (PreH25 (j + 1 - i) ltac:(lia)).

  lia.
Qed.

Lemma proof_of_solver_safety_wit_16_split_goal_2 : solver_safety_wit_16_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  specialize (PreH25 (j + 1 - i) ltac:(lia)).

  lia.
Qed.

Lemma proof_of_solver_safety_wit_16 : solver_safety_wit_16.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_16_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_16_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists sorted raw_sorted (repeat_Z 0 (n + 1)).
  split_pure_spatial.
  - cancel (IntArray.full a (2 * n) raw_sorted).
    cancel (Int64Array.full retval (n + 1)
      (repeat_Z 0 (n + 1))).
  - split_pures.
    all: try (dump_pre_spatial; assumption).
    all: try (dump_pre_spatial; lia).
    all: try (dump_pre_spatial; intros; eauto; lia).
    all: try (dump_pre_spatial; intros k Hk; apply PreH11; lia).
    all: try (dump_pre_spatial; intros k Hk;
      eapply candidate_bounds_permutation__initialization; eauto; lia).
    + dump_pre_spatial.
      unfold CompetitionOuterState.
      refine (conj _ (conj _ (conj _ _))).
      * unfold SubjectBoundary.
        split.
        -- lia.
        -- left. reflexivity.
      * unfold repeat_Z.
        rewrite Zlength_correct, repeat_length.
        lia.
      * unfold repeat_Z.
        rewrite Znth_repeat by lia.
        reflexivity.
      * intros k Hk.
        unfold repeat_Z.
        rewrite Znth_repeat by lia.
        rewrite completed_contribution_at_zero__initialization.
        reflexivity.
    + dump_pre_spatial.
      intros k Hk.
      unfold repeat_Z.
      rewrite Znth_repeat by lia.
      lia.
Qed.

Lemma proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists sorted raw_sorted totals.
  split_pure_spatial.
  - cancel (IntArray.full a (2 * n) raw_sorted).
    cancel (Int64Array.full total (n + 1) totals).
  - split_pures.
    all: try (dump_pre_spatial; assumption).
    all: try (dump_pre_spatial; lia).
    all: try (dump_pre_spatial; intros; eauto; lia).
    all: try (dump_pre_spatial;
      eapply competition_inner_from_outer_empty__initialization; eauto).
    dump_pre_spatial.
    intros k Hk.
    specialize (PreH19 k ltac:(lia)).
    lia.
Qed.

Lemma proof_of_solver_entail_wit_3_1 : solver_entail_wit_3_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hdefault : forall k, 0 <= k < n ->
    Znth k sorted (@inhabitant (Z * Z) H0) = Znth k sorted (0, 0)).
  { intros k Hk. unfold Znth. apply nth_indep.
    apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia.
    rewrite <- Zlength_correct. lia. }
  pose proof (PreH16 i ltac:(lia)) as [Hsubject_i Hskill_i].
  pose proof (PreH16 j ltac:(lia)) as [Hsubject_j Hskill_j].
  pose proof (PreH17 j ltac:(lia)) as [_ Hskill_bounds].
  rewrite Hdefault in Hsubject_i, Hskill_i, Hsubject_j, Hskill_j by lia.
  assert (Hsubject : CandidateSubject sorted j = CandidateSubject sorted i).
  { unfold CandidateSubject. lia. }
  assert (Hskill : Znth (2 * j + 1) raw_sorted 0 = CandidateSkill sorted j).
  { unfold CandidateSkill. exact Hskill_j. }
  assert (Hraw_bounds : -10000 <= Znth (2 * j + 1) raw_sorted 0 <= 10000).
  { rewrite Hdefault in Hskill_bounds by lia. lia. }
  assert (Hlength : Zlength totals = n + 1).
  { destruct PreH24 as [_ [_ [_ [_ [_ [_ [Hlen _]]]]]]]. lia. }
  pose proof (competition_inner_step_positive__inner_update sorted i j prefix
    totals (Znth (2 * j + 1) raw_sorted 0) PreH24 ltac:(lia)
    Hsubject Hskill ltac:(lia)) as Hstate.
  Exists sorted raw_sorted (replace_Znth (j + 1 - i)
    (Znth (j + 1 - i) totals 0 + (prefix + Znth (2 * j + 1) raw_sorted 0)) totals).
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + intros k Hk. destruct (Z.eq_dec k (j + 1 - i)) as [Heq|Hneq].
      * subst k. rewrite Znth_replace_Znth_Same by lia.
        pose proof (PreH25 (j + 1 - i) ltac:(lia)).
        pose proof (PreH26 (j + 1 - i) ltac:(lia)). lia.
      * rewrite Znth_replace_Znth_Diff by lia.
        pose proof (PreH25 k Hk). lia.
    + intros k Hk. rewrite Znth_replace_Znth_Diff by lia.
      apply PreH26. lia.
Qed.

Lemma proof_of_solver_entail_wit_3_2 : solver_entail_wit_3_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hdefault : forall k, 0 <= k < n ->
    Znth k sorted (@inhabitant (Z * Z) H0) = Znth k sorted (0, 0)).
  { intros k Hk. unfold Znth. apply nth_indep.
    apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia.
    rewrite <- Zlength_correct. lia. }
  pose proof (PreH16 i ltac:(lia)) as [Hsubject_i Hskill_i].
  pose proof (PreH16 j ltac:(lia)) as [Hsubject_j Hskill_j].
  pose proof (PreH17 j ltac:(lia)) as [_ Hskill_bounds].
  rewrite Hdefault in Hsubject_i, Hskill_i, Hsubject_j, Hskill_j by lia.
  assert (Hsubject : CandidateSubject sorted j = CandidateSubject sorted i).
  { unfold CandidateSubject. lia. }
  assert (Hskill : Znth (2 * j + 1) raw_sorted 0 = CandidateSkill sorted j).
  { unfold CandidateSkill. exact Hskill_j. }
  assert (Hraw_bounds : -10000 <= Znth (2 * j + 1) raw_sorted 0 <= 10000).
  { rewrite Hdefault in Hskill_bounds by lia. lia. }
  pose proof (competition_inner_step_nonpositive__inner_update sorted i j prefix
    totals (Znth (2 * j + 1) raw_sorted 0) PreH24 ltac:(lia)
    Hsubject Hskill ltac:(lia)) as Hstate.
  Exists sorted raw_sorted totals.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + intros k Hk. pose proof (PreH25 k Hk). lia.
    + intros k Hk. apply PreH26. lia.
Qed.

Lemma proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hboundary : SubjectBoundary sorted j).
  { unfold SubjectBoundary. split; [lia |]. right; left; lia. }
  pose proof (competition_outer_from_inner_boundary__outer_advance
    sorted i j prefix totals ltac:(lia) Hboundary PreH22) as Houter.
  Exists sorted raw_sorted totals.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hij : i < j).
  { assert (i <> j) by (intro Heq; subst i; contradiction). lia. }
  assert (Hdefault : forall k, 0 <= k < n ->
    Znth k sorted (@inhabitant (Z * Z) H0) = Znth k sorted (0,0)).
  { intros k Hk. unfold Znth. apply nth_indep.
    rewrite Zlength_correct in PreH13.
    lia. }
  assert (Hchange : CandidateSubject sorted j <> CandidateSubject sorted i).
  { unfold CandidateSubject. rewrite <- !Hdefault by lia.
    rewrite <- (proj1 (PreH15 j ltac:(lia))),
      <- (proj1 (PreH15 i ltac:(lia))). exact PreH1. }
  assert (Hboundary : SubjectBoundary sorted j).
  { apply (subject_boundary_from_sorted_change__outer_advance sorted i j);
      try assumption; try lia.
    destruct PreH23 as [_ [_ [_ [_ [Hsame _]]]]].
    apply Hsame. exact Hij. }
  pose proof (competition_outer_from_inner_boundary__outer_advance
    sorted i j prefix totals Hij Hboundary PreH23) as Houter.
  Exists sorted raw_sorted totals.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i = n) by lia.
  subst i.
  pose proof PreH18 as Houter_parts.
  unfold CompetitionOuterState in Houter_parts.
  destruct Houter_parts as [_ [Hlen [Hzero _]]].
  rewrite PreH12 in Hlen.
  pose proof
    (competition_answer_prefix_zero__answer_scan
       totals n ltac:(lia) Hlen Hzero) as Hanswer.
  Exists sorted raw_sorted totals.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
Qed.

Lemma proof_of_solver_entail_wit_6_1 : solver_entail_wit_6_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH23 k ltac:(lia)) as Htotal_bounds.
  pose proof
    (competition_answer_prefix_step_take__answer_scan
       totals n k answer PreH22 ltac:(lia) ltac:(lia)) as Hanswer.
  assert (Hanswer' :
    CompetitionAnswerPrefix totals n ((k + 1) - 1)
      (Znth k totals 0)).
  { replace ((k + 1) - 1) with k by lia. exact Hanswer. }
  Exists sorted raw_sorted totals.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
Qed.

Lemma proof_of_solver_entail_wit_6_2 : solver_entail_wit_6_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof
    (competition_answer_prefix_step_keep__answer_scan
       totals n k answer PreH22 ltac:(lia) ltac:(lia)) as Hanswer.
  assert (Hanswer' :
    CompetitionAnswerPrefix totals n ((k + 1) - 1) answer).
  { replace ((k + 1) - 1) with k by lia. exact Hanswer. }
  Exists sorted raw_sorted totals.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
Qed.

Lemma proof_of_solver_return_wit_1 : solver_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists sorted raw_sorted.
  split_pure_spatial.
  - cancel (IntArray.full a (2 * n) raw_sorted).
  - split_pures; dump_pre_spatial; try assumption.
    assert (Hlast : k - 1 = n) by lia.
    rewrite Hlast in PreH21.
    rewrite <- PreH12 in PreH20, PreH21.
    eapply (competition_full_state_implies_spec__final_result
      m students sorted totals answer); eauto; lia.
Qed.
