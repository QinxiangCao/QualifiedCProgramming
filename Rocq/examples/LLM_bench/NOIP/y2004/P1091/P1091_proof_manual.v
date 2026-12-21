From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2004.P1091 Require Import P1091_c_program P1091_goal.
From SimpleC.EE.LLM_bench.NOIP.y2004.P1091 Require Import P1091_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2004.P1091.P1091_lib.
Local Open Scope sac.

Lemma proof_of_choir_singing_safety_wit_10_split_goal_1 : choir_singing_safety_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H : ChoirLeftInnerProgress values left_values i _ |- _ =>
      pose proof (proj1 H j ltac:(lia)) as Hlength
  end.
  pose proof (choir_left_length_bounds values j _ Hlength) as Hbounds.
  lia || int_auto.
Qed.

Lemma proof_of_choir_singing_safety_wit_10_split_goal_2 : choir_singing_safety_wit_10_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H : ChoirLeftInnerProgress values left_values i _ |- _ =>
      pose proof (proj1 H j ltac:(lia)) as Hlength
  end.
  pose proof (choir_left_length_bounds values j _ Hlength) as Hbounds.
  lia || int_auto.
Qed.

Lemma proof_of_choir_singing_safety_wit_10 : choir_singing_safety_wit_10.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_choir_singing_safety_wit_10_split_goal_1.
  - Goal_apply proof_of_choir_singing_safety_wit_10_split_goal_2.
Qed.

Lemma proof_of_choir_singing_safety_wit_12_split_goal_1 : choir_singing_safety_wit_12_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H : ChoirLeftInnerProgress values left_values i _ |- _ =>
      pose proof (proj1 H j ltac:(lia)) as Hlength
  end.
  pose proof (choir_left_length_bounds values j _ Hlength) as Hbounds.
  lia || int_auto.
Qed.

Lemma proof_of_choir_singing_safety_wit_12_split_goal_2 : choir_singing_safety_wit_12_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H : ChoirLeftInnerProgress values left_values i _ |- _ =>
      pose proof (proj1 H j ltac:(lia)) as Hlength
  end.
  pose proof (choir_left_length_bounds values j _ Hlength) as Hbounds.
  lia || int_auto.
Qed.

Lemma proof_of_choir_singing_safety_wit_12 : choir_singing_safety_wit_12.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_choir_singing_safety_wit_12_split_goal_1.
  - Goal_apply proof_of_choir_singing_safety_wit_12_split_goal_2.
Qed.

Lemma proof_of_choir_singing_safety_wit_27_split_goal_1 : choir_singing_safety_wit_27_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength heights n values).
  Intros_p Hvalues.
  dump_pre_spatial.
  match goal with
  | H : ChoirRightInnerProgress values right_values i _ |- _ =>
      pose proof (proj1 H j ltac:(lia)) as Hlength
  end.
  pose proof (choir_right_length_bounds values j _ Hlength) as Hbounds.
  lia || int_auto.
Qed.

Lemma proof_of_choir_singing_safety_wit_27_split_goal_2 : choir_singing_safety_wit_27_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength heights n values).
  Intros_p Hvalues.
  dump_pre_spatial.
  match goal with
  | H : ChoirRightInnerProgress values right_values i _ |- _ =>
      pose proof (proj1 H j ltac:(lia)) as Hlength
  end.
  pose proof (choir_right_length_bounds values j _ Hlength) as Hbounds.
  lia || int_auto.
Qed.

Lemma proof_of_choir_singing_safety_wit_27 : choir_singing_safety_wit_27.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_choir_singing_safety_wit_27_split_goal_1.
  - Goal_apply proof_of_choir_singing_safety_wit_27_split_goal_2.
Qed.

Lemma proof_of_choir_singing_safety_wit_29_split_goal_1 : choir_singing_safety_wit_29_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength heights n values).
  Intros_p Hvalues.
  dump_pre_spatial.
  match goal with
  | H : ChoirRightInnerProgress values right_values i _ |- _ =>
      pose proof (proj1 H j ltac:(lia)) as Hlength
  end.
  pose proof (choir_right_length_bounds values j _ Hlength) as Hbounds.
  lia || int_auto.
Qed.

Lemma proof_of_choir_singing_safety_wit_29_split_goal_2 : choir_singing_safety_wit_29_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength heights n values).
  Intros_p Hvalues.
  dump_pre_spatial.
  match goal with
  | H : ChoirRightInnerProgress values right_values i _ |- _ =>
      pose proof (proj1 H j ltac:(lia)) as Hlength
  end.
  pose proof (choir_right_length_bounds values j _ Hlength) as Hbounds.
  lia || int_auto.
Qed.

Lemma proof_of_choir_singing_safety_wit_29 : choir_singing_safety_wit_29.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_choir_singing_safety_wit_29_split_goal_1.
  - Goal_apply proof_of_choir_singing_safety_wit_29_split_goal_2.
Qed.

Lemma proof_of_choir_singing_safety_wit_43_split_goal_1 : choir_singing_safety_wit_43_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength heights n values).
  Intros_p Hlength.
  assert (Hleft : ChoirDPLeftPrefix values left_values (Zlength values)) by
    (rewrite Hlength; assumption).
  assert (Hright : ChoirDPRightSuffix values right_values 0) by assumption.
  pose proof (choir_peak_length_from_dp__best_prefix_fold
    values left_values right_values i Hleft Hright ltac:(lia)) as [_ Hbounds].
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_choir_singing_safety_wit_43_split_goal_2 : choir_singing_safety_wit_43_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength heights n values).
  Intros_p Hlength.
  assert (Hleft : ChoirDPLeftPrefix values left_values (Zlength values)) by
    (rewrite Hlength; assumption).
  assert (Hright : ChoirDPRightSuffix values right_values 0) by assumption.
  pose proof (choir_peak_length_from_dp__best_prefix_fold
    values left_values right_values i Hleft Hright ltac:(lia)) as [_ Hbounds].
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_choir_singing_safety_wit_43 : choir_singing_safety_wit_43.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_choir_singing_safety_wit_43_split_goal_1.
  - Goal_apply proof_of_choir_singing_safety_wit_43_split_goal_2.
Qed.

Lemma proof_of_choir_singing_safety_wit_44_split_goal_1 : choir_singing_safety_wit_44_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength heights n values).
  Intros_p Hlength.
  assert (Hleft : ChoirDPLeftPrefix values left_values (Zlength values)) by
    (rewrite Hlength; assumption).
  assert (Hright : ChoirDPRightSuffix values right_values 0) by assumption.
  pose proof (choir_peak_length_from_dp__best_prefix_fold
    values left_values right_values i Hleft Hright ltac:(lia)) as [_ Hbounds].
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_choir_singing_safety_wit_44_split_goal_2 : choir_singing_safety_wit_44_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength heights n values).
  Intros_p Hlength.
  assert (Hleft : ChoirDPLeftPrefix values left_values (Zlength values)) by
    (rewrite Hlength; assumption).
  assert (Hright : ChoirDPRightSuffix values right_values 0) by assumption.
  pose proof (choir_peak_length_from_dp__best_prefix_fold
    values left_values right_values i Hleft Hright ltac:(lia)) as [_ Hbounds].
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_choir_singing_safety_wit_44 : choir_singing_safety_wit_44.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_choir_singing_safety_wit_44_split_goal_1.
  - Goal_apply proof_of_choir_singing_safety_wit_44_split_goal_2.
Qed.

Lemma proof_of_choir_singing_entail_wit_1_split_goal_1 : choir_singing_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto); dump_pre_spatial; constructor.
Qed.

Lemma proof_of_choir_singing_entail_wit_1_split_goal_2 : choir_singing_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto); dump_pre_spatial; constructor.
Qed.

Lemma proof_of_choir_singing_entail_wit_1_split_goal_spatial : choir_singing_entail_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold IntArray.undef_full.
  sep_apply (IntArray.undef_seg_split_to_undef_seg (&("increasing")) 0 n 100 ltac:(lia)).
  sep_apply (IntArray.undef_seg_split_to_undef_seg (&("decreasing")) 0 n 100 ltac:(lia)).
  cancel (IntArray.undef_seg (&("increasing")) 0 n).
  cancel (IntArray.undef_seg (&("increasing")) n 100).
  cancel (IntArray.undef_seg (&("decreasing")) 0 n).
  cancel (IntArray.undef_seg (&("decreasing")) n 100).
Qed.

Lemma proof_of_choir_singing_entail_wit_1 : choir_singing_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_choir_singing_entail_wit_1_split_goal_spatial.
  - Goal_apply proof_of_choir_singing_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_choir_singing_entail_wit_1_split_goal_2.
Qed.

Lemma proof_of_choir_singing_entail_wit_2_split_goal_1 : choir_singing_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply Forall_app. split.
  - assumption.
  - constructor; [reflexivity | constructor].
Qed.

Lemma proof_of_choir_singing_entail_wit_2_split_goal_2 : choir_singing_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply Forall_app. split.
  - assumption.
  - constructor; [reflexivity | constructor].
Qed.

Lemma proof_of_choir_singing_entail_wit_2 : choir_singing_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_choir_singing_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_choir_singing_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_choir_singing_entail_wit_3_split_goal_1 : choir_singing_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold ChoirDPLeftPrefix.
  split.
  - intros k Hrange. lia.
  - unfold sublist. cbn [Z.to_nat skipn].
    assert (Hprefix : forall (k : nat) (xs : list Z),
      Forall (eq 1) xs -> Forall (eq 1) (firstn k xs)).
    { induction k as [| k IH]; intros xs Hxs.
      - constructor.
      - destruct xs as [| x xs]; simpl.
        + constructor.
        + inversion Hxs; subst. constructor; [reflexivity | apply IH; assumption]. }
    apply Hprefix. assumption.
Qed.

Lemma proof_of_choir_singing_entail_wit_3 : choir_singing_entail_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_choir_singing_entail_wit_3_split_goal_1.
Qed.

Lemma proof_of_choir_singing_entail_wit_4 : choir_singing_entail_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength heights n values).
  Intros_p Hvalues.
  prop_apply_p (IntArray.full_Zlength (&( "increasing" )) n left_values).
  Intros_p Hleft.
  Exists left_values right_values.
  split_pure_spatial.
  - try cancel (IntArray.full heights n values).
    try cancel (IntArray.full (&( "increasing" )) n left_values).
    try cancel (IntArray.undef_seg (&( "increasing" )) n 100).
    try cancel (IntArray.full (&( "decreasing" )) n right_values).
    try cancel (IntArray.undef_seg (&( "decreasing" )) n 100); try cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    replace (i - 1 + 1) with i by lia.
    apply choir_left_inner_progress_base__ones_initialization; auto; lia.
Qed.

Lemma proof_of_choir_singing_entail_wit_5_1_split_goal_1 : choir_singing_entail_wit_5_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (j - 1 + 1) with j by lia.
  apply choir_left_step_update_without_lengths__left_dp; try assumption; try lia.
Qed.

Lemma proof_of_choir_singing_entail_wit_5_1 : choir_singing_entail_wit_5_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_choir_singing_entail_wit_5_1_split_goal_1.
Qed.

Lemma proof_of_choir_singing_entail_wit_5_2_split_goal_1 : choir_singing_entail_wit_5_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (j - 1 + 1) with j by lia.
  apply choir_left_step_keep_without_lengths__left_dp; try assumption; try lia.
Qed.

Lemma proof_of_choir_singing_entail_wit_5_2 : choir_singing_entail_wit_5_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_choir_singing_entail_wit_5_2_split_goal_1.
Qed.

Lemma proof_of_choir_singing_entail_wit_5_3_split_goal_1 : choir_singing_entail_wit_5_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (j - 1 + 1) with j by lia.
  apply choir_left_step_keep_without_lengths__left_dp; try assumption; try lia.
Qed.

Lemma proof_of_choir_singing_entail_wit_5_3 : choir_singing_entail_wit_5_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_choir_singing_entail_wit_5_3_split_goal_1.
Qed.

Lemma proof_of_choir_singing_entail_wit_6 : choir_singing_entail_wit_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength heights n values).
  Intros_p Hvalues.
  prop_apply_p (IntArray.full_Zlength (&( "increasing" )) n left_values).
  Intros_p Hleft.
  Exists left_values right_values.
  split_pure_spatial.
  - try cancel (IntArray.full heights n values).
    try cancel (IntArray.full (&( "increasing" )) n left_values).
    try cancel (IntArray.undef_seg (&( "increasing" )) n 100).
    try cancel (IntArray.full (&( "decreasing" )) n right_values).
    try cancel (IntArray.undef_seg (&( "decreasing" )) n 100); try cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    replace (j + 1) with 0 in PreH8 by lia.
    apply choir_left_progress_complete__left_dp_transitions; auto; lia.
Qed.

Lemma proof_of_choir_singing_entail_wit_7 : choir_singing_entail_wit_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength heights n values).
  Intros_p Hheights.
  prop_apply_p (IntArray.full_Zlength (&("decreasing")) n right_values).
  Intros_p Hright.
  Exists left_values right_values.
  split_pure_spatial.
  - cancel (IntArray.full heights n values).
    cancel (IntArray.full (&("increasing")) n left_values).
    cancel (IntArray.undef_seg (&("increasing")) n 100).
    cancel (IntArray.full (&("decreasing")) n right_values).
    cancel (IntArray.undef_seg (&("decreasing")) n 100).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + replace n with i by lia. assumption.
    + replace (n - 1 + 1) with (Zlength values) by lia.
      apply choir_right_suffix_from_ones__phase_bridges; [lia | assumption].
Qed.

Lemma proof_of_choir_singing_entail_wit_8 : choir_singing_entail_wit_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength heights n values).
  Intros_p Hheights.
  prop_apply_p (IntArray.full_Zlength (&("decreasing")) n right_values).
  Intros_p Hright.
  Exists left_values right_values.
  split_pure_spatial.
  - cancel (IntArray.full heights n values).
    cancel (IntArray.full (&("increasing")) n left_values).
    cancel (IntArray.undef_seg (&("increasing")) n 100).
    cancel (IntArray.full (&("decreasing")) n right_values).
    cancel (IntArray.undef_seg (&("decreasing")) n 100).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    eapply choir_right_inner_progress_base__phase_bridges; try lia; assumption.
Qed.

Lemma proof_of_choir_singing_entail_wit_9_1_split_goal_1 : choir_singing_entail_wit_9_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hlength : j < Zlength values).
  {
    destruct PreH10 as [Hcomputed _].
    specialize (Hcomputed j ltac:(lia)).
    destruct Hcomputed as [indices [[Hvalid _] _]].
    exact (proj2 (proj1 Hvalid)).
  }
  eapply choir_right_update__right_dp; try lia; assumption.
Qed.

Lemma proof_of_choir_singing_entail_wit_9_1 : choir_singing_entail_wit_9_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_choir_singing_entail_wit_9_1_split_goal_1.
Qed.

Lemma proof_of_choir_singing_entail_wit_9_2_split_goal_1 : choir_singing_entail_wit_9_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply choir_right_keep__right_dp; [lia | assumption].
Qed.

Lemma proof_of_choir_singing_entail_wit_9_2 : choir_singing_entail_wit_9_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_choir_singing_entail_wit_9_2_split_goal_1.
Qed.

Lemma proof_of_choir_singing_entail_wit_9_3_split_goal_1 : choir_singing_entail_wit_9_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply choir_right_keep__right_dp; [lia | assumption].
Qed.

Lemma proof_of_choir_singing_entail_wit_9_3 : choir_singing_entail_wit_9_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_choir_singing_entail_wit_9_3_split_goal_1.
Qed.

Lemma proof_of_choir_singing_entail_wit_10 : choir_singing_entail_wit_10.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength heights n values).
  Intros_p Hheights.
  prop_apply_p (IntArray.full_Zlength (&("decreasing")) n right_values).
  Intros_p Hright.
  Exists left_values right_values.
  split_pure_spatial.
  - cancel (IntArray.full heights n values).
    cancel (IntArray.full (&("increasing")) n left_values).
    cancel (IntArray.undef_seg (&("increasing")) n 100).
    cancel (IntArray.full (&("decreasing")) n right_values).
    cancel (IntArray.undef_seg (&("decreasing")) n 100).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    replace (i - 1 + 1) with i by lia.
    assert (j = Zlength values) by lia. subst j.
    eapply choir_right_progress_complete__right_dp_transitions; try lia; assumption.
Qed.

Lemma proof_of_choir_singing_entail_wit_11_split_goal_1 : choir_singing_entail_wit_11_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  left. auto.
Qed.

Lemma proof_of_choir_singing_entail_wit_11_split_goal_2 : choir_singing_entail_wit_11_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace 0 with (i + 1) by lia. assumption.
Qed.

Lemma proof_of_choir_singing_entail_wit_11 : choir_singing_entail_wit_11.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_choir_singing_entail_wit_11_split_goal_1.
  - Goal_apply proof_of_choir_singing_entail_wit_11_split_goal_2.
Qed.

Lemma proof_of_choir_singing_entail_wit_12_1 : choir_singing_entail_wit_12_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength heights n values).
  Intros_p Hlength.
  assert (Hleft : ChoirDPLeftPrefix values left_values (Zlength values)) by
    (rewrite Hlength; assumption).
  assert (Hright : ChoirDPRightSuffix values right_values 0) by assumption.
  assert (Hbest : ChoirBestPrefix values i best) by assumption.
  assert (Hindex : 0 <= i < Zlength values) by lia.
  pose proof (choir_peak_length_from_dp__best_prefix_fold
    values left_values right_values i Hleft Hright Hindex) as [Hpeak Hbounds].
  pose proof (choir_best_prefix_step_take__best_prefix_fold
    values i best (Znth i left_values 0 + Znth i right_values 0 - 1) Hbest Hindex Hpeak ltac:(lia)) as Hnext.
  destruct (Z.eq_dec (i + 1) n) as [Hlast | Hcontinue].
  - Right.
    assert (Hfinished : ChoirBestPrefix values (Zlength values) (Znth i left_values 0 + Znth i right_values 0 - 1)) by
      (rewrite Hlength, <- Hlast; exact Hnext).
    pose proof (choir_best_prefix_minimum_removals
      values left_values right_values (Znth i left_values 0 + Znth i right_values 0 - 1)
      ltac:(lia) Hleft Hright Hfinished) as Hanswer.
    rewrite Hlength in Hanswer.
    split_pure_spatial.
    + sep_apply (IntArray.full_to_undef_full (&("increasing")) n left_values).
      sep_apply (IntArray.undef_full_to_undef_seg (&("increasing")) n).
      sep_apply (IntArray.undef_seg_merge_to_undef_full (&("increasing")) 0 n 100 ltac:(lia)).
      sep_apply (IntArray.full_to_undef_full (&("decreasing")) n right_values).
      sep_apply (IntArray.undef_full_to_undef_seg (&("decreasing")) n).
      sep_apply (IntArray.undef_seg_merge_to_undef_full (&("decreasing")) 0 n 100 ltac:(lia)).
      cancel (IntArray.full heights n values).
      replace ((&("increasing")) + 0 * sizeof(INT)) with (&("increasing")) by lia.
      replace (100 - 0) with 100 by lia.
      cancel (IntArray.undef_full (&("increasing")) 100).
      replace ((&("decreasing")) + 0 * sizeof(INT)) with (&("decreasing")) by lia.
      cancel (IntArray.undef_full (&("decreasing")) 100).
    + split_pures; dump_pre_spatial; first [assumption | lia].
  - Left. Exists left_values right_values.
    split_pure_spatial.
    + cancel (IntArray.full heights n values).
      cancel (IntArray.full (&("increasing")) n left_values).
      cancel (IntArray.full (&("decreasing")) n right_values).
      cancel (IntArray.undef_seg (&("increasing")) n 100).
      cancel (IntArray.undef_seg (&("decreasing")) n 100).
    + split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_choir_singing_entail_wit_12_2 : choir_singing_entail_wit_12_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength heights n values).
  Intros_p Hlength.
  assert (Hleft : ChoirDPLeftPrefix values left_values (Zlength values)) by
    (rewrite Hlength; assumption).
  assert (Hright : ChoirDPRightSuffix values right_values 0) by assumption.
  assert (Hbest : ChoirBestPrefix values i best) by assumption.
  assert (Hindex : 0 <= i < Zlength values) by lia.
  pose proof (choir_peak_length_from_dp__best_prefix_fold
    values left_values right_values i Hleft Hright Hindex) as [Hpeak Hbounds].
  pose proof (choir_best_prefix_step_keep__best_prefix_fold
    values i best (Znth i left_values 0 + Znth i right_values 0 - 1) Hbest Hindex Hpeak ltac:(lia) ltac:(lia)) as Hnext.
  destruct (Z.eq_dec (i + 1) n) as [Hlast | Hcontinue].
  - Right.
    assert (Hfinished : ChoirBestPrefix values (Zlength values) best) by
      (rewrite Hlength, <- Hlast; exact Hnext).
    pose proof (choir_best_prefix_minimum_removals
      values left_values right_values best
      ltac:(lia) Hleft Hright Hfinished) as Hanswer.
    rewrite Hlength in Hanswer.
    split_pure_spatial.
    + sep_apply (IntArray.full_to_undef_full (&("increasing")) n left_values).
      sep_apply (IntArray.undef_full_to_undef_seg (&("increasing")) n).
      sep_apply (IntArray.undef_seg_merge_to_undef_full (&("increasing")) 0 n 100 ltac:(lia)).
      sep_apply (IntArray.full_to_undef_full (&("decreasing")) n right_values).
      sep_apply (IntArray.undef_full_to_undef_seg (&("decreasing")) n).
      sep_apply (IntArray.undef_seg_merge_to_undef_full (&("decreasing")) 0 n 100 ltac:(lia)).
      cancel (IntArray.full heights n values).
      replace ((&("increasing")) + 0 * sizeof(INT)) with (&("increasing")) by lia.
      replace (100 - 0) with 100 by lia.
      cancel (IntArray.undef_full (&("increasing")) 100).
      replace ((&("decreasing")) + 0 * sizeof(INT)) with (&("decreasing")) by lia.
      cancel (IntArray.undef_full (&("decreasing")) 100).
    + split_pures; dump_pre_spatial; first [assumption | lia].
  - Left. Exists left_values right_values.
    split_pure_spatial.
    + cancel (IntArray.full heights n values).
      cancel (IntArray.full (&("increasing")) n left_values).
      cancel (IntArray.full (&("decreasing")) n right_values).
      cancel (IntArray.undef_seg (&("increasing")) n 100).
      cancel (IntArray.undef_seg (&("decreasing")) n 100).
    + split_pures; dump_pre_spatial; first [assumption | lia].
Qed.
