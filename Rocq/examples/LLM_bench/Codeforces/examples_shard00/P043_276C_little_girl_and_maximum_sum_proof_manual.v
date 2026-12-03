From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P043_276C_little_girl_and_maximum_sum_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P043_276C_little_girl_and_maximum_sum_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P043_276C_little_girl_and_maximum_sum_lib.
Local Open Scope sac.

Lemma proof_of_solver_safety_wit_6_split_goal_1 : solver_safety_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (proj1 PreH24) as Hlen.
  destruct (Z.eq_dec (Znth i rights 0) (Znth i lefts 0 - 1)) as [Heq | Hneq].
  - rewrite Heq.
    rewrite Znth_replace_Znth_Same by lia.
    specialize (PreH25 (Znth i lefts 0 - 1) ltac:(lia)).
    int_auto.
  - rewrite Znth_replace_Znth_Diff by lia.
    specialize (PreH25 (Znth i rights 0) ltac:(lia)).
    int_auto.
Qed.

Lemma proof_of_solver_safety_wit_6_split_goal_2 : solver_safety_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (proj1 PreH24) as Hlen.
  destruct (Z.eq_dec (Znth i rights 0) (Znth i lefts 0 - 1)) as [Heq | Hneq].
  - rewrite Heq.
    rewrite Znth_replace_Znth_Same by lia.
    specialize (PreH25 (Znth i lefts 0 - 1) ltac:(lia)).
    int_auto.
  - rewrite Znth_replace_Znth_Diff by lia.
    specialize (PreH25 (Znth i rights 0) ltac:(lia)).
    int_auto.
Qed.

Lemma proof_of_solver_safety_wit_6 : solver_safety_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_6_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_6_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_16_split_goal_1 : solver_safety_wit_16_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Znth_app_left__dot_product_accumulation by lia.
  pose proof (PreH24 i ltac:(lia)) as Hv.
  pose proof (PreH25 i ltac:(lia)) as Hf.
  assert (Hp : 0 <= Znth i values_sorted 0 * Znth i frequencies_sorted 0 <= 200000 * q) by nia.
  assert (Hiq : i * q <= 200000 * 200000) by nia.
  int_auto.
Qed.

Lemma proof_of_solver_safety_wit_16_split_goal_2 : solver_safety_wit_16_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Znth_app_left__dot_product_accumulation by lia.
  pose proof (PreH24 i ltac:(lia)) as Hv.
  pose proof (PreH25 i ltac:(lia)) as Hf.
  assert (Hp : 0 <= Znth i values_sorted 0 * Znth i frequencies_sorted 0 <= 200000 * q) by nia.
  assert (Hiq : i * q <= 200000 * 200000) by nia.
  int_auto.
Qed.

Lemma proof_of_solver_safety_wit_16 : solver_safety_wit_16.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_16_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_16_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_17_split_goal_1 : solver_safety_wit_17_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Znth_app_left__dot_product_accumulation by lia.
  pose proof (PreH24 i ltac:(lia)) as Hv.
  pose proof (PreH25 i ltac:(lia)) as Hf.
  assert (Hp : 0 <= Znth i values_sorted 0 * Znth i frequencies_sorted 0 <= 200000 * q) by nia.
  assert (Hiq : i * q <= 200000 * 200000) by nia.
  int_auto.
Qed.

Lemma proof_of_solver_safety_wit_17_split_goal_2 : solver_safety_wit_17_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Znth_app_left__dot_product_accumulation by lia.
  pose proof (PreH24 i ltac:(lia)) as Hv.
  pose proof (PreH25 i ltac:(lia)) as Hf.
  assert (Hp : 0 <= Znth i values_sorted 0 * Znth i frequencies_sorted 0 <= 200000 * q) by nia.
  assert (Hiq : i * q <= 200000 * 200000) by nia.
  int_auto.
Qed.

Lemma proof_of_solver_safety_wit_17 : solver_safety_wit_17.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_17_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_17_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_1_split_goal_1 : solver_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold repeat_Z. rewrite Znth_repeat. lia.
Qed.

Lemma proof_of_solver_entail_wit_1_split_goal_2 : solver_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold repeat_Z. apply DifferencePrefix_zero__difference_initialization. lia.
Qed.

Lemma proof_of_solver_entail_wit_1_split_goal_3 : solver_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH8. apply PreH7; lia.
Qed.

Lemma proof_of_solver_entail_wit_1_split_goal_4 : solver_entail_wit_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: apply PreH6; lia.
Qed.









Lemma proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_1_split_goal_3.
  - Goal_apply proof_of_solver_entail_wit_1_split_goal_4.
Qed.

Lemma proof_of_solver_entail_wit_2_split_goal_1 : solver_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  specialize (PreH18 i ltac:(lia)).
  specialize (PreH19 i ltac:(lia)). lia.
Qed.

Lemma proof_of_solver_entail_wit_2_split_goal_2 : solver_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  specialize (PreH18 i ltac:(lia)).
  specialize (PreH19 i ltac:(lia)). lia.
Qed.

Lemma proof_of_solver_entail_wit_2_split_goal_3 : solver_entail_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  specialize (PreH18 i ltac:(lia)).
  specialize (PreH19 i ltac:(lia)). lia.
Qed.

Lemma proof_of_solver_entail_wit_2_split_goal_4 : solver_entail_wit_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  specialize (PreH18 i ltac:(lia)).
  specialize (PreH19 i ltac:(lia)). lia.
Qed.

Lemma proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_2_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_2_split_goal_3.
  - Goal_apply proof_of_solver_entail_wit_2_split_goal_4.
Qed.

Lemma proof_of_solver_entail_wit_3_split_goal_1 : solver_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (proj1 PreH24) as Hlen.
  set (lo := Znth i lefts 0 - 1) in *.
  set (hi := Znth i rights 0) in *.
  pose proof (PreH25 k H) as Hk.
  pose proof (PreH25 lo ltac:(lia)) as Hlo.
  pose proof (PreH25 hi ltac:(lia)) as Hhi.
  destruct (Z.eq_dec k hi), (Z.eq_dec k lo), (Z.eq_dec hi lo); subst;
    repeat first [rewrite Znth_replace_Znth_Same by (rewrite ?Zlength_replace_Znth; lia)
                 | rewrite Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia)]; try lia.
  rewrite e0. rewrite Znth_replace_Znth_Same by lia. lia.
Qed.

Lemma proof_of_solver_entail_wit_3_split_goal_2 : solver_entail_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  specialize (PreH21 i ltac:(lia)).
  assert (Hdefault : Znth i queries inhabitant = Znth i queries (0, 0)).
  { unfold Znth. apply nth_indep.
    pose proof (Zlength_correct queries). lia. }
  rewrite Hdefault in PreH21.
  eapply DifferencePrefix_query_step__query_difference_update; eauto; lia.
Qed.

Lemma proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_3_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_3_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_4_split_goal_1 : solver_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  specialize (PreH17 k ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_entail_wit_4_split_goal_2 : solver_entail_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply DifferencePrefix_complete_to_CoveragePrefixState_one__coverage_prefix.
  - lia.
  - intros j Hj.
    assert (Hread : Znth j queries inhabitant = Znth j queries (0, 0)).
    { unfold Znth. apply nth_indep.
      rewrite Zlength_correct in Hj. lia. }
    rewrite <- Hread.
    apply PreH12. rewrite PreH4. exact Hj.
  - replace i with q in PreH16 by lia.
    rewrite PreH4 in PreH16.
    exact PreH16.
Qed.









Lemma proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_4_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_5_split_goal_2 : solver_entail_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply CoveragePrefixState_step__coverage_prefix.
  - intros j Hj.
    assert (Hread : Znth j queries inhabitant = Znth j queries (0, 0)).
    { unfold Znth. apply nth_indep.
      rewrite Zlength_correct in Hj. lia. }
    rewrite <- Hread.
    apply PreH12. rewrite PreH4. exact Hj.
  - lia.
  - exact PreH16.
Qed.
Lemma proof_of_solver_entail_wit_5_split_goal_1 : solver_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hstate : CoveragePrefixState queries n (i+1)
    (replace_Znth i (Znth i diff_data 0 + Znth (i-1) diff_data 0) diff_data)).
  { eapply (proof_of_solver_entail_wit_5_split_goal_2 values queries lefts rights n q diff_data diff i); eauto. }
  destruct (Z.eq_dec k i) as [-> | Hne].
  - destruct Hstate as [_ [_ [Hcoverage _]]].
    rewrite Hcoverage by lia. unfold QueryCoverage.
    pose proof (set_card_Z_range_bounds__coverage_prefix 0 (Zlength queries)
      (fun j : Z => fst (Znth j queries (0,0)) <= i <= snd (Znth j queries (0,0)))
      (Zlength_nonneg queries)); lia.
  - pose proof (proj1 PreH16) as Hlen.
    rewrite Znth_replace_Znth_Diff by lia; apply PreH17; exact H.
Qed.


Lemma proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_5_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_5_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i = n) by lia.
  subst i.
  pose proof PreH16 as Hstate.
  pose proof Hstate as Hstate_parts.
  unfold CoveragePrefixState in Hstate_parts.
  destruct Hstate_parts as [Hdiff_len _].
  Exists (sublist 0 n diff_data) (sublist n (n + 1) diff_data).
  split_pure_spatial.
  - sep_apply_l_atomic
      (Int64Array.full_split_to_full diff n (n + 1) diff_data).
    + dump_pre_spatial. lia.
    + replace (n + 1 - n) with 1 by lia.
      cancel.
  - repeat split_pures.
    all: dump_pre_spatial.
    all: try assumption.
    all: try lia.
    all: try (rewrite Zlength_sublist by lia; lia).
    all: try (apply CoveragePrefixState_complete_to_CoverageProfile__coverage_prefix;
              exact Hstate).
    all: try (apply CoverageProfile_bounds__coverage_prefix with
                (queries := queries) (n := n);
              [exact PreH4 |
               apply CoveragePrefixState_complete_to_CoverageProfile__coverage_prefix;
               exact Hstate]).
Qed.

Lemma proof_of_solver_entail_wit_7_split_goal_1 : solver_entail_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply Permutation_pointwise_bounds__sorting_setup with (input := values).
  - intros j Hj; apply PreH13; lia.
  - exact PreH1.
  - lia.
Qed.







Lemma proof_of_solver_entail_wit_7 : solver_entail_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_7_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_8 : solver_entail_wit_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  - Exists values_sorted frequencies sorted tail.
    split_pure_spatial.
    + sep_apply_r_atomic
        (Int64Array.full_merge_to_full diff n (n + 1)
          sorted tail).
      * dump_pre_spatial; lia.
      * replace (n + 1 - n) with 1 by lia.
        cancel (Int64Array.full diff n sorted).
        cancel (Int64Array.full
          (diff + n * sizeof(INT64)) 1 tail).
        cancel (Int64Array.full a n values_sorted).
        cancel (IntArray.full left q lefts).
        cancel (IntArray.full right q rights).
    + split_pures; dump_pre_spatial; try lia; try assumption.
      intros k Hk.
      eapply Permutation_pointwise_bounds__sorting_setup
        with (input := frequencies) (lo := 0) (hi := q).
      * intros j Hj. apply PreH22; lia.
      * exact PreH1.
      * lia.
Qed.

Lemma proof_of_solver_entail_wit_9 : solver_entail_wit_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  - Exists values_sorted frequencies frequencies_sorted tail.
    split_pure_spatial.
    + cancel (Int64Array.full a n values_sorted).
      cancel (IntArray.full left q lefts).
      cancel (IntArray.full right q rights).
      cancel (Int64Array.full diff (n + 1)
        (frequencies_sorted ++ tail)).
    + split_pures; dump_pre_spatial; try lia; try assumption.
      unfold DotProductPrefix, DotProduct.
      repeat split; try lia.
Qed.

Lemma proof_of_solver_entail_wit_10 : solver_entail_wit_10.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists values_sorted frequencies frequencies_sorted tail.
  assert (Hread : Znth i (frequencies_sorted ++ tail) 0 = Znth i frequencies_sorted 0).
  { apply Znth_app_left__dot_product_accumulation. lia. }
  rewrite Hread.
  pose proof (PreH24 i ltac:(lia)) as Hv.
  pose proof (PreH25 i ltac:(lia)) as Hf.
  assert (Hp : 0 <= Znth i values_sorted 0 * Znth i frequencies_sorted 0 <= 200000 * q) by nia.
  pose proof (DotProductPrefix_step__dot_product_accumulation values_sorted frequencies_sorted i answer ltac:(lia) PreH28) as Hstep.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia; try nia.
Qed.

Lemma proof_of_solver_return_wit_1_split_goal_1 : solver_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i = n) by lia.
  assert (Hquery_bounds :
    forall j, 0 <= j < Zlength queries ->
      0 <= fst (Znth j queries (0, 0)) <=
           snd (Znth j queries (0, 0)) /\
      snd (Znth j queries (0, 0)) < n).
  {
    intros j Hj.
    pose proof (PreH12 j ltac:(lia)) as Hq.
    assert (Hdefault : Znth j queries inhabitant = Znth j queries (0, 0)).
    {
      unfold Znth. apply nth_indep.
      rewrite Zlength_correct in Hj. lia.
    }
    rewrite Hdefault in Hq.
    exact Hq.
  }
  pose proof
    (DotProductPrefix_complete__final_optimality
      values_sorted frequencies_sorted i answer PreH28 ltac:(lia)) as Hanswer.
  destruct
    (DotProduct_transport_permutation__final_optimality
      frequencies_sorted frequencies (Permutation_sym PreH22)
      values_sorted ltac:(lia))
    as [arranged [Harranged Hdot]].
  assert (Harranged_len : Zlength arranged = n).
  {
    rewrite Zlength_correct.
    rewrite <- (Permutation_length Harranged).
    rewrite <- Zlength_correct. exact PreH15.
  }
  unfold Spec, MaxMin.max_value_of_subset, MaxMin.max_object_of_subset.
  exists arranged. split.
  - split.
    + eapply Permutation_trans; eauto.
    + intros candidate Hcandidate.
      assert (Hcandidate_len : Zlength candidate = n).
      {
        rewrite Zlength_correct.
        rewrite <- (Permutation_length Hcandidate).
        rewrite <- Zlength_correct. symmetry. exact PreH3.
      }
      rewrite (QueryReplyTotal_as_DotProduct__final_optimality
        candidate queries frequencies n
        Hcandidate_len PreH21 Hquery_bounds).
      rewrite (QueryReplyTotal_as_DotProduct__final_optimality
        arranged queries frequencies n
        Harranged_len PreH21 Hquery_bounds).
      rewrite <- Hdot.
      eapply sorted_DotProduct_maximal__final_optimality.
      * lia.
      * exact PreH20.
      * exact PreH23.
      * eapply Permutation_trans.
        -- apply Permutation_sym. exact PreH19.
        -- exact Hcandidate.
      * apply Permutation_sym. exact PreH22.
  - rewrite (QueryReplyTotal_as_DotProduct__final_optimality
      arranged queries frequencies n
      Harranged_len PreH21 Hquery_bounds).
    rewrite <- Hdot. symmetry. exact Hanswer.
Qed.

Lemma proof_of_solver_return_wit_1 : solver_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_return_wit_1_split_goal_1.
Qed.

