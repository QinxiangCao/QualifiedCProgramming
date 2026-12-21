From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2021.P7960 Require Import p7960_goal.
From SimpleC.EE.LLM_bench.NOIP.y2021.P7960 Require Import p7960_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2021.P7960.p7960_lib.
Local Open Scope sac.

Lemma proof_of_has_seven_digit_entail_wit_1_split_goal_1 : has_seven_digit_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold RemainingDigitsContainSeven.
  reflexivity.
Qed.

Lemma proof_of_has_seven_digit_entail_wit_1 : has_seven_digit_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_has_seven_digit_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_has_seven_digit_entail_wit_2_split_goal_1 : has_seven_digit_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold RemainingDigitsContainSeven in *.
  rewrite zdiv_equiv by lia.
  assert (Hlast : value_2 mod 10 <> 7).
  { intro Hmod.
    apply PreH1.
    rewrite (Zquot.Zrem_Zmod_pos value_2 10 ltac:(lia) ltac:(lia)).
    exact Hmod. }
  pose proof (decimal_drop_nonseven__decimal_digits value_2 PreH3 Hlast) as Hdrop.
  rewrite Hdrop in PreH5.
  exact PreH5.
Qed.

Lemma proof_of_has_seven_digit_entail_wit_2_split_goal_2 : has_seven_digit_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite zdiv_equiv by lia.
  apply Z.div_le_upper_bound; lia.
Qed.

Lemma proof_of_has_seven_digit_entail_wit_2_split_goal_3 : has_seven_digit_entail_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite zdiv_equiv by lia.
  apply Z.div_le_lower_bound; lia.
Qed.

Lemma proof_of_has_seven_digit_entail_wit_2 : has_seven_digit_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_has_seven_digit_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_has_seven_digit_entail_wit_2_split_goal_2.
  - Goal_apply proof_of_has_seven_digit_entail_wit_2_split_goal_3.
Qed.

Lemma proof_of_has_seven_digit_return_wit_1_split_goal_1 : has_seven_digit_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hvalue : value_2 = 0) by lia.
  subst value_2.
  unfold RemainingDigitsContainSeven in *.
  intro Hseven.
  apply decimal_zero_no_seven__decimal_digits.
  apply PreH4.
  exact Hseven.
Qed.

Lemma proof_of_has_seven_digit_return_wit_1 : has_seven_digit_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_has_seven_digit_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_has_seven_digit_return_wit_2_split_goal_1 : has_seven_digit_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold RemainingDigitsContainSeven in *.
  apply PreH5.
  apply decimal_last_digit_seven__decimal_digits.
  rewrite <- (Zquot.Zrem_Zmod_pos value_2 10 ltac:(lia) ltac:(lia)).
  exact PreH1.
Qed.

Lemma proof_of_has_seven_digit_return_wit_2 : has_seven_digit_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_has_seven_digit_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_build_number_answers_entail_wit_1_split_goal_1 : build_number_answers_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold SieveAfterEarlierDivisors.
  intros number [Hlower Hupper].
  right.
  split; [now apply PreH1 |].
  intros (divisor & quotient & Hdivisor & _ & _ & _).
  lia.
Qed.

Lemma proof_of_build_number_answers_entail_wit_1 : build_number_answers_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_build_number_answers_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_build_number_answers_entail_wit_2_split_goal_1 : build_number_answers_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold SieveDuringMultiples, SieveAfterEarlierDivisors in *.
  intro number. intro Hbound.
  specialize (PreH8 number Hbound).
  destruct PreH8 as [[Hznth Hforbidden] | [Hznth Hnot]].
  - left. split; [exact Hznth |].
    left. exact Hforbidden.
  - right. split; [exact Hznth |].
    intro Hprocessed.
    destruct Hprocessed as [Hforbidden | [Hless [quotient [Hpositive Hmultiple]]]].
    + exact (Hnot Hforbidden).
    + assert (Hpositive_impossible : False) by nia.
      contradiction.
Qed.

Lemma proof_of_build_number_answers_entail_wit_2_split_goal_2 : build_number_answers_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  exact (Z.rem_same seed ltac:(lia)).
Qed.

Lemma proof_of_build_number_answers_entail_wit_2 : build_number_answers_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_build_number_answers_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_build_number_answers_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_build_number_answers_entail_wit_3 : build_number_answers_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength forbidden 10000001
    (replace_Znth multiple 1 flags)).
  Intros_p Hflags_len_updated.
  rewrite Zlength_replace_Znth in Hflags_len_updated.
  Exists (replace_Znth multiple 1 flags).
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      pose proof (proj1 (Z.rem_divide multiple seed ltac:(lia)) PreH6) as Hmultiple_divides.
      destruct Hmultiple_divides as [old_quotient Hold_product].
      replace multiple with (old_quotient * seed) by (symmetry; exact Hold_product).
      replace (old_quotient * seed + seed) with ((old_quotient + 1) * seed) by nia.
      rewrite Z.rem_mul by lia. reflexivity.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold SieveDuringMultiples in *.
      intro number. intro Hbound.
      specialize (PreH8 number Hbound).
      destruct (Z.eq_dec number multiple) as [Hequal | Hneq].
      { subst number.
        left; split.
        { rewrite Znth_replace_Znth_Same by lia. reflexivity. }
        { right; split; [lia |].
          pose proof (proj1 (Z.rem_divide multiple seed ltac:(lia)) PreH6) as Hmultiple_divides.
          destruct Hmultiple_divides as [old_quotient Hold_product].
          assert (Hold_positive : 0 < old_quotient) by nia.
          exists old_quotient; split; [exact Hold_positive |].
          rewrite Hold_product. exact (Z.mul_comm old_quotient seed). } }
      { rewrite Znth_replace_Znth_Diff by lia.
        destruct PreH8 as [[Hznth Hold] | [Hznth Hold]].
        { left; split; [exact Hznth |].
          destruct Hold as [Hforbidden | Hprocessed].
          { left. exact Hforbidden. }
          { destruct Hprocessed as [Hlt_old [old_q [Hold_positive Hold_product]]].
            right; split; [lia |].
            exists old_q; split; assumption. } }
        { right; split; [exact Hznth |].
          intro Hnew.
          apply Hold.
          destruct Hnew as [Hforbidden | Hnew_multiple].
          { left. exact Hforbidden. }
          { pose proof (multiples_frontier__sieve_transition seed multiple number
              ltac:(assumption) ltac:(assumption) PreH6) as Hfrontier.
            apply Hfrontier in Hnew_multiple.
            destruct Hnew_multiple as [Hold_frontier | Hequal].
            { right. exact Hold_frontier. }
            { contradiction. } } } }
Qed.

Lemma proof_of_build_number_answers_entail_wit_4_1_split_goal_1 : build_number_answers_entail_wit_4_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold SieveAfterEarlierDivisors, SieveDuringMultiples in *.
  intro number. intro Hbound.
  specialize (PreH8 number Hbound).
  destruct PreH8 as [[Hznth Hprocessed] | [Hznth Hnot]].
  - left. split; [exact Hznth |].
    destruct Hprocessed as [Hforbidden | Hmultiple].
    + destruct Hforbidden as [divisor [quotient [[Hdivisor_lower Hdivisor_upper]
        [Hpositive [Hmultiple Hseven]]]]].
      exists divisor, quotient. split; [lia |].
      split; [exact Hpositive |].
      split; [exact Hmultiple | exact Hseven].
    + destruct Hmultiple as [Hless [quotient [Hpositive Hmultiple]]].
      exists seed, quotient.
      split; [lia |]. split; [exact Hpositive |].
      split; [exact Hmultiple | exact PreH7].
  - right. split; [exact Hznth |].
    intro Hforbidden_new.
    apply Hnot.
    destruct Hforbidden_new as [divisor [quotient [[Hdivisor_lower Hdivisor_upper] [Hpositive [Hmultiple Hseven]]]]].
    destruct (Z_lt_ge_dec divisor seed) as [Hdivisor_lt | Hdivisor_ge].
    + left. exists divisor, quotient. split; [lia |].
      split; [exact Hpositive |].
      split; [exact Hmultiple | exact Hseven].
    + assert (Hdivisor_eq : divisor = seed) by lia. subst divisor.
      right. split; [lia |].
      exists quotient. split; [exact Hpositive | exact Hmultiple].
Qed.

Lemma proof_of_build_number_answers_entail_wit_4_1 : build_number_answers_entail_wit_4_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_build_number_answers_entail_wit_4_1_split_goal_1.
Qed.

Lemma proof_of_build_number_answers_entail_wit_4_2_split_goal_1 : build_number_answers_entail_wit_4_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold SieveAfterEarlierDivisors in *.
  intro number. intro Hbound.
  specialize (PreH8 number Hbound).
  destruct PreH8 as [[Hznth Hforbidden] | [Hznth Hnot]].
  - left. split; [exact Hznth |].
    destruct Hforbidden as [divisor [quotient [[Hlower Hupper] [Hpositive [Hmultiple Hseven]]]]].
    destruct (Z_lt_ge_dec divisor seed) as [Hlt | Hge].
    + exists divisor, quotient. split; [lia |].
      split; [exact Hpositive |].
      split; [exact Hmultiple | exact Hseven].
    + assert (Heq : divisor = seed) by lia. subst divisor.
      contradiction.
  - right. split; [exact Hznth |].
    intro Hforbidden_new.
    apply Hnot.
    destruct Hforbidden_new as [divisor [quotient [[Hlower Hupper] [Hpositive [Hmultiple Hseven]]]]].
    destruct (Z_lt_ge_dec divisor seed) as [Hlt | Hge].
    + exists divisor, quotient. split; [lia |].
      split; [exact Hpositive |].
      split; [exact Hmultiple | exact Hseven].
    + assert (Heq : divisor = seed) by lia. subst divisor.
      contradiction.
Qed.

Lemma proof_of_build_number_answers_entail_wit_4_2 : build_number_answers_entail_wit_4_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_build_number_answers_entail_wit_4_2_split_goal_1.
Qed.

Lemma proof_of_build_number_answers_entail_wit_4_3_split_goal_1 : build_number_answers_entail_wit_4_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold SieveAfterEarlierDivisors in *.
  assert (Hseed_bound : 1 <= seed <= 10000000) by lia.
  pose proof (PreH5 seed Hseed_bound) as Hseed_state.
  destruct Hseed_state as [[Hznth Hforbidden] | [Hznth_zero Hnot]].
  - destruct Hforbidden as [divisor [old_quotient [[Hdivisor_lower Hdivisor_upper] [Hold_positive [Hseed_product Hseven]]]]].
    intro number. intro Hbound.
    pose proof (PreH5 number Hbound) as Hnumber_state.
    destruct Hnumber_state as [[Hznth_number Hforbidden_number] | [Hznth_zero_number Hnot_number]].
    + left. split; [exact Hznth_number |].
      destruct Hforbidden_number as [d [q [[Hd_lower Hd_upper] [Hq_positive [Hnumber_product Hd_seven]]]]].
      destruct (Z_lt_ge_dec d seed) as [Hd_lt | Hd_ge].
      * exists d, q. split; [lia |].
        split; [exact Hq_positive |].
        split; [exact Hnumber_product | exact Hd_seven].
      * exfalso. lia.
    + right. split; [exact Hznth_zero_number |].
      intro Hnew.
      apply Hnot_number.
      destruct Hnew as [d [q [[Hd_lower Hd_upper] [Hq_positive [Hnumber_product Hd_seven]]]]].
      destruct (Z_lt_ge_dec d seed) as [Hd_lt | Hd_ge].
      * exists d, q. split; [lia |].
        split; [exact Hq_positive |].
        split; [exact Hnumber_product | exact Hd_seven].
      * assert (Hd_eq : d = seed) by lia. subst d.
        pose proof (earlier_divisor_transitive__sieve_transition seed divisor old_quotient
          ltac:(lia) Hold_positive Hseed_product Hseven q Hq_positive) as Hold.
        rewrite Hnumber_product. exact Hold.
  - contradiction.
Qed.

Lemma proof_of_build_number_answers_entail_wit_4_3 : build_number_answers_entail_wit_4_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_build_number_answers_entail_wit_4_3_split_goal_1.
Qed.

Lemma proof_of_build_number_answers_entail_wit_5_split_goal_1 : build_number_answers_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CompletedAnswerSuffix.
  intros completed [Hcompleted Hupper].
  lia.
Qed.

Lemma proof_of_build_number_answers_entail_wit_5_split_goal_2 : build_number_answers_entail_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  change (exists candidate : Z,
    ((10000000 < candidate /\ ~ ForbiddenNumber candidate) /\
      forall other : Z,
        (10000000 < other /\ ~ ForbiddenNumber other) -> candidate <= other) /\
    candidate = 10000001).
  exists 10000001.
  split.
  - split.
    + split; [lia | exact number_game_upper_sentinel_is_reportable].
    + intros other Hother.
      lia.
  - reflexivity.
Qed.

Lemma proof_of_build_number_answers_entail_wit_5_split_goal_3 : build_number_answers_entail_wit_5_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hseed : seed = 10000001) by lia.
  subst seed.
  exact PreH4.
Qed.

Lemma proof_of_build_number_answers_entail_wit_5 : build_number_answers_entail_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_build_number_answers_entail_wit_5_split_goal_1.
  - Goal_apply proof_of_build_number_answers_entail_wit_5_split_goal_2.
  - Goal_apply proof_of_build_number_answers_entail_wit_5_split_goal_3.
Qed.

Lemma proof_of_build_number_answers_entail_wit_6_1 : build_number_answers_entail_wit_6_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength answers 10000001
    (replace_Znth number (-1) built_answers)).
  Intros_p HlengthUpdated.
  rewrite Zlength_replace_Znth in HlengthUpdated.
  Exists flags (replace_Znth number (-1) built_answers).
  split_pure_spatial.
  - cancel (IntArray.full answers 10000001 (replace_Znth number (-1) built_answers)).
    cancel (IntArray.full forbidden 10000001 flags).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      pose proof (final_sieve_forbidden__answer_suffix flags number PreH6 ltac:(lia) PreH1) as Hforbidden.
      exact (next_minimum_predecessor__answer_suffix number next_reportable ltac:(lia) PreH7 Hforbidden).
    + dump_pre_spatial.
      intros completed Hcompleted.
      destruct (Z.eq_dec completed number) as [Heq | Hneq].
      * subst completed. left. split.
        -- exact (final_sieve_forbidden__answer_suffix flags number PreH6 ltac:(lia) PreH1).
        -- rewrite Znth_replace_Znth_Same by lia. reflexivity.
      * assert (HsuffixRange : number < completed <= 10000000) by lia.
        pose proof (PreH8 completed HsuffixRange) as Hanswer.
        rewrite Znth_replace_Znth_Diff by (lia || (intro Heq'; apply Hneq; symmetry; exact Heq')).
        exact Hanswer.
Qed.

Lemma proof_of_build_number_answers_entail_wit_6_2_split_goal_1 : build_number_answers_entail_wit_6_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec number 10000000) as [Heq | Hneq].
  - subst number.
    assert (Hforbidden : ForbiddenNumber 10000000) by exact forbidden_10000000__answer_suffix.
    apply (completed_sieve_equivalence__answer_suffix 10000000 ltac:(lia)) in Hforbidden.
    destruct (PreH6 10000000 ltac:(lia)) as [[Hone _] | [_ Hnot]]; [lia | contradiction].
  - assert (HltNumber : number < 10000000) by lia.
    pose proof (out_of_range_answer_implies_length__answer_suffix built_answers number ltac:(lia) PreH8 HltNumber) as Hlen.
    intros completed Hcompleted.
    destruct (Z.eq_dec completed number) as [Heq | Hneq'].
    + subst completed. right. split.
      * exact (final_sieve_reportable__answer_suffix flags number PreH6 ltac:(lia) PreH1).
      * rewrite Znth_replace_Znth_Same by lia. exact PreH7.
    + assert (HsuffixRange : number < completed <= 10000000) by lia.
      pose proof (PreH8 completed HsuffixRange) as Hanswer.
      rewrite Znth_replace_Znth_Diff by (lia || (intro Heq'; apply Hneq'; symmetry; exact Heq')).
      exact Hanswer.
Qed.

Lemma proof_of_build_number_answers_entail_wit_6_2_split_goal_2 : build_number_answers_entail_wit_6_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  exact (next_reportable_self_predecessor__answer_suffix number ltac:(lia)
    (final_sieve_reportable__answer_suffix flags number PreH6 ltac:(lia) PreH1)).
Qed.

Lemma proof_of_build_number_answers_entail_wit_6_2 : build_number_answers_entail_wit_6_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_build_number_answers_entail_wit_6_2_split_goal_1.
  - Goal_apply proof_of_build_number_answers_entail_wit_6_2_split_goal_2.
Qed.

Lemma proof_of_build_number_answers_return_wit_1_split_goal_1 : build_number_answers_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  assert (Hnumber : number = 0) by lia.
  subst number.
  assumption.
Qed.

Lemma proof_of_build_number_answers_return_wit_1 : build_number_answers_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_build_number_answers_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_number_game_answer_return_wit_1_split_goal_1 : number_game_answer_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  unfold CompletedAnswerSuffix in PreH3.
  apply PreH3.
  lia.
Qed.

Lemma proof_of_number_game_answer_return_wit_1 : number_game_answer_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_number_game_answer_return_wit_1_split_goal_1.
Qed.
