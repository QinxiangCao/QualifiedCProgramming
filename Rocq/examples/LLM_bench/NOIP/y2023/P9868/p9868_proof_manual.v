From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2023.P9868 Require Import p9868_goal.
From SimpleC.EE.LLM_bench.NOIP.y2023.P9868 Require Import p9868_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2023.P9868.p9868_lib.
Local Open Scope sac.

Lemma proof_of_word_extreme_entail_wit_1 : word_extreme_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray2.full_Zlength words 3000 3000 dictionary).
  Intros_p Hdict.
  split_pures.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact PreH1.
    + dump_pre_spatial. exact PreH2.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact PreH3.
    + dump_pre_spatial. exact PreH4.
    + dump_pre_spatial. exact PreH5.
    + dump_pre_spatial. exact PreH6.
    + sep_apply (IntArray2.full_split_to_missing_i words row 3000 3000 dictionary); try lia.
      change (IntArray2.ElemArray.full (IntArray2.row_addr words 3000 row) 3000
        (Znth row dictionary (@nil Z))) with
        (IntArray.full (words + row * 3000 * sizeof ( INT )) 3000
        (Znth row dictionary (@nil Z))).
      prop_apply (IntArray.full_Zlength (words + row * 3000 * sizeof ( INT )) 3000
        (Znth row dictionary (@nil Z))).
      Intros_p Hrow.
      dump_pre_spatial.
      rewrite (Znth_indep dictionary row inhabitant (@nil Z)) by lia.
      apply LetterExtreme_singleton__word_extrema.
      lia.
Qed.

Lemma proof_of_word_extreme_entail_wit_2_1 : word_extreme_entail_wit_2_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray2.full_Zlength words 3000 3000 dictionary).
  Intros_p Hdict.
  subst find_maximum.
  split_pures.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact PreH4.
    + dump_pre_spatial. exact PreH5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact PreH8.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + sep_apply (IntArray2.full_split_to_missing_i words row 3000 3000 dictionary); try lia.
      change (IntArray2.ElemArray.full (IntArray2.row_addr words 3000 row) 3000
        (Znth row dictionary (@nil Z))) with
        (IntArray.full (words + row * 3000 * sizeof ( INT )) 3000
        (Znth row dictionary (@nil Z))).
      prop_apply (IntArray.full_Zlength (words + row * 3000 * sizeof ( INT )) 3000
        (Znth row dictionary (@nil Z))).
      Intros_p Hrow.
      dump_pre_spatial.
      rewrite (Znth_indep dictionary row inhabitant (@nil Z)) in PreH1 by lia.
      rewrite (Znth_indep dictionary row inhabitant (@nil Z)) by lia.
      eapply LetterExtreme_min_step_new__word_extrema.
      * lia.
      * lia.
      * exact PreH11.
      * exact PreH1.
Qed.

Lemma proof_of_word_extreme_entail_wit_2_2_split_goal_1 : word_extreme_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst find_maximum.
  destruct (LetterExtreme_witness__word_extrema 0 (Znth row dictionary (@nil Z)) column extreme PreH11)
    as [letter Hmember].
  assert (Hrow_valid : row < Zlength dictionary).
  { destruct (Z_lt_ge_dec row (Zlength dictionary)) as [Hvalid | Hbad].
    - exact Hvalid.
    - exfalso.
      rewrite (Znth_ge_Zlength__word_extrema dictionary row (@nil Z)) in Hmember by exact Hbad.
      unfold sublist in Hmember.
      simpl in Hmember.
      destruct (Z.to_nat column) as [| column_nat]; simpl in Hmember; contradiction.
  }
  rewrite (Znth_indep dictionary row inhabitant (@nil Z)) in PreH1 by lia.
  eapply LetterExtreme_min_step_keep__word_extrema.
  - lia.
  - exact PreH11.
  - lia.
Qed.

Lemma proof_of_word_extreme_entail_wit_2_2 : word_extreme_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_word_extreme_entail_wit_2_2_split_goal_1.
Qed.

Lemma proof_of_word_extreme_entail_wit_2_3 : word_extreme_entail_wit_2_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray2.full_Zlength words 3000 3000 dictionary).
  Intros_p Hdict.
  split_pures.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact PreH4.
    + dump_pre_spatial. exact PreH5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact PreH8.
    + dump_pre_spatial. exact PreH9.
    + dump_pre_spatial. exact PreH10.
    + sep_apply (IntArray2.full_split_to_missing_i words row 3000 3000 dictionary); try lia.
      change (IntArray2.ElemArray.full (IntArray2.row_addr words 3000 row) 3000
        (Znth row dictionary (@nil Z))) with
        (IntArray.full (words + row * 3000 * sizeof ( INT )) 3000
        (Znth row dictionary (@nil Z))).
      prop_apply (IntArray.full_Zlength (words + row * 3000 * sizeof ( INT )) 3000
        (Znth row dictionary (@nil Z))).
      Intros_p Hrow.
      dump_pre_spatial.
      rewrite (Znth_indep dictionary row inhabitant (@nil Z)) in PreH1 by lia.
      rewrite (Znth_indep dictionary row inhabitant (@nil Z)) by lia.
      eapply LetterExtreme_max_step_new__word_extrema.
      * lia.
      * lia.
      * exact PreH2.
      * exact PreH11.
      * lia.
Qed.

Lemma proof_of_word_extreme_entail_wit_2_4_split_goal_1 : word_extreme_entail_wit_2_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (LetterExtreme_witness__word_extrema find_maximum
      (Znth row dictionary (@nil Z)) column extreme PreH11) as [letter Hmember].
  assert (Hrow_valid : row < Zlength dictionary).
  { destruct (Z_lt_ge_dec row (Zlength dictionary)) as [Hvalid | Hbad].
    - exact Hvalid.
    - exfalso.
      rewrite (Znth_ge_Zlength__word_extrema dictionary row (@nil Z)) in Hmember by exact Hbad.
      unfold sublist in Hmember.
      simpl in Hmember.
      destruct (Z.to_nat column) as [| column_nat]; simpl in Hmember; contradiction.
  }
  rewrite (Znth_indep dictionary row inhabitant (@nil Z)) in PreH1 by lia.
  eapply LetterExtreme_max_step_keep__word_extrema.
  - lia.
  - exact PreH2.
  - exact PreH11.
  - exact PreH1.
Qed.

Lemma proof_of_word_extreme_entail_wit_2_4 : word_extreme_entail_wit_2_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_word_extreme_entail_wit_2_4_split_goal_1.
Qed.

Lemma proof_of_word_extreme_return_wit_1_split_goal_1 : word_extreme_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hcolumn : column = width) by lia.
  subst column.
  exact PreH9.
Qed.

Lemma proof_of_word_extreme_return_wit_1 : word_extreme_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_word_extreme_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_dictionary_winners_entail_wit_1_split_goal_1 : dictionary_winners_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(intros; unfold DictionaryExtremaPrefix; intros row0 Hrow0; lia).
Qed.

Lemma proof_of_dictionary_winners_entail_wit_1 : dictionary_winners_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_dictionary_winners_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_dictionary_winners_entail_wit_2 : dictionary_winners_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength minimum_letters count
    (replace_Znth row retval minimums)).
  prop_apply_p (IntArray.full_Zlength maximum_letters count
    (replace_Znth row retval_2 maximums)).
  Intros_p Hlenmin.
  Intros_p Hlenmax.
  rewrite Zlength_replace_Znth in Hlenmin, Hlenmax.
  Exists (replace_Znth row retval minimums) (replace_Znth row retval_2 maximums).
  split_pure_spatial.
  - cancel (IntArray.full maximum_letters count
      (replace_Znth row retval_2 maximums)).
    cancel (IntArray.full minimum_letters count
      (replace_Znth row retval minimums)).
    cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold DictionaryExtremaPrefix in *.
      intros row0 Hrow0.
      assert (Hcases : row0 < row \/ row0 = row \/ row < row0) by lia.
      destruct Hcases as [Hlt | [Heq | Hgt]].
      -- specialize (PreH10 row0 ltac:(lia)).
         destruct PreH10 as [Hmin0 Hmax0].
         split.
         ++ rewrite Znth_replace_Znth_Diff by lia. assumption.
         ++ rewrite Znth_replace_Znth_Diff by lia. assumption.
      -- subst row0; split.
         ++ rewrite Znth_replace_Znth_Same by lia. assumption.
         ++ rewrite Znth_replace_Znth_Same by lia. assumption.
      -- lia.
Qed.

Lemma proof_of_dictionary_winners_entail_wit_3_split_goal_1 : dictionary_winners_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(intros; unfold DictionaryWinnerPrefix; intros row0 Hrow0; lia).
Qed.

Lemma proof_of_dictionary_winners_entail_wit_3_split_goal_2 : dictionary_winners_entail_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(intros; assert (row = count) by lia; subst row; assumption).
Qed.

Lemma proof_of_dictionary_winners_entail_wit_3 : dictionary_winners_entail_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_dictionary_winners_entail_wit_3_split_goal_1.
  Goal_apply proof_of_dictionary_winners_entail_wit_3_split_goal_2.
Qed.

Lemma proof_of_dictionary_winners_entail_wit_4_split_goal_1 : dictionary_winners_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold SmallerThanOtherMaxima.
  intros other Hbounds Hneq.
  lia.
Qed.

Lemma proof_of_dictionary_winners_entail_wit_4 : dictionary_winners_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dictionary_winners_entail_wit_4_split_goal_1.
Qed.

Lemma proof_of_dictionary_winners_entail_wit_5_1_split_goal_1 : dictionary_winners_entail_wit_5_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intro Hsmall.
  unfold SmallerThanOtherMaxima in Hsmall.
  specialize (Hsmall other ltac:(lia) ltac:(assumption)) as Hlt.
  lia.
Qed.

Lemma proof_of_dictionary_winners_entail_wit_5_1 : dictionary_winners_entail_wit_5_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dictionary_winners_entail_wit_5_1_split_goal_1.
Qed.

Lemma proof_of_dictionary_winners_entail_wit_5_2_split_goal_1 : dictionary_winners_entail_wit_5_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intro Hsmall.
  unfold SmallerThanOtherMaxima in Hsmall.
  apply PreH14.
  unfold SmallerThanOtherMaxima.
  intros index Hbound Hneq.
  apply Hsmall; [ lia | assumption ].
Qed.

Lemma proof_of_dictionary_winners_entail_wit_5_2 : dictionary_winners_entail_wit_5_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dictionary_winners_entail_wit_5_2_split_goal_1.
Qed.

Lemma proof_of_dictionary_winners_entail_wit_5_3_split_goal_1 : dictionary_winners_entail_wit_5_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold SmallerThanOtherMaxima in *.
  intros index Hbounds Hneq.
  destruct (Z.lt_trichotomy index other) as [Hlt | [Heq | Hgt]].
  - exact (PreH14 index (conj (proj1 Hbounds) Hlt) Hneq).
  - subst index.
    exact PreH1.
  - lia.
Qed.

Lemma proof_of_dictionary_winners_entail_wit_5_3 : dictionary_winners_entail_wit_5_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dictionary_winners_entail_wit_5_3_split_goal_1.
Qed.

Lemma proof_of_dictionary_winners_entail_wit_5_4_split_goal_1 : dictionary_winners_entail_wit_5_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intro Hsmall.
  unfold SmallerThanOtherMaxima in Hsmall.
  apply PreH14.
  unfold SmallerThanOtherMaxima.
  intros index Hbound Hneq.
  apply Hsmall; [ lia | assumption ].
Qed.

Lemma proof_of_dictionary_winners_entail_wit_5_4 : dictionary_winners_entail_wit_5_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dictionary_winners_entail_wit_5_4_split_goal_1.
Qed.

Lemma proof_of_dictionary_winners_entail_wit_5_5_split_goal_1 : dictionary_winners_entail_wit_5_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst other.
  unfold SmallerThanOtherMaxima in *.
  intros index Hbounds Hneq.
  apply PreH13.
  - lia.
  - exact Hneq.
Qed.

Lemma proof_of_dictionary_winners_entail_wit_5_5 : dictionary_winners_entail_wit_5_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dictionary_winners_entail_wit_5_5_split_goal_1.
Qed.

Lemma proof_of_dictionary_winners_entail_wit_5_6_split_goal_1 : dictionary_winners_entail_wit_5_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intro Hsmall.
  subst other.
  apply PreH13.
  unfold SmallerThanOtherMaxima in Hsmall |- *.
  intros index Hbound Hneq.
  apply Hsmall; [ lia | assumption ].
Qed.

Lemma proof_of_dictionary_winners_entail_wit_5_6 : dictionary_winners_entail_wit_5_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dictionary_winners_entail_wit_5_6_split_goal_1.
Qed.

Lemma proof_of_dictionary_winners_entail_wit_6_1 : dictionary_winners_entail_wit_6_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hother : other = count) by lia.
  subst other.
  prop_apply_p (IntArray.full_Zlength winners count
    (replace_Znth row can_win flags)).
  Intros_p Hflags_updated_len.
  assert (Hflags_len : Zlength flags = count).
  { rewrite Zlength_replace_Znth in Hflags_updated_len. exact Hflags_updated_len. }
  subst can_win.
  Exists minimums maximums (replace_Znth row 1 flags).
  split_pure_spatial.
  - cancel (IntArray2.full words 3000 3000 dictionary).
    cancel (IntArray.full minimum_letters count minimums).
    cancel (IntArray.full maximum_letters count maximums).
    cancel (IntArray.full winners count (replace_Znth row 1 flags)).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact PreH13.
    + dump_pre_spatial.
      eapply DictionaryWinnerPrefix_step__winner_semantics with (value := 1).
      * split; lia.
      * exact Hflags_len.
      * exact PreH14.
      * left. split; [reflexivity |].
        eapply CanRearrangeToFirst_of_smaller__winner_semantics.
        -- split; lia.
        -- exact PreH8.
        -- exact PreH10.
        -- exact PreH13.
        -- exact PreH12.
Qed.

Lemma proof_of_dictionary_winners_entail_wit_6_2 : dictionary_winners_entail_wit_6_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hother : other = count) by lia.
  subst other.
  prop_apply_p (IntArray.full_Zlength winners count
    (replace_Znth row can_win flags)).
  Intros_p Hflags_updated_len.
  assert (Hflags_len : Zlength flags = count).
  { rewrite Zlength_replace_Znth in Hflags_updated_len. exact Hflags_updated_len. }
  subst can_win.
  assert (Hrow_length : forall index, 0 <= index < count ->
    IntArray2.full words 3000 3000 dictionary |--
    “ Zlength (Znth index dictionary []) = 3000 ”).
  {
    intros index Hi.
    sep_apply_l_atomic (IntArray2.full_split_to_missing_i words index 3000 3000 dictionary ltac:(lia)).
    prop_apply_p (IntArray.full_Zlength (IntArray2.row_addr words 3000 index) 3000
      (Znth index dictionary [])).
    Intros_p Hlen.
    dump_pre_spatial. exact Hlen.
  }
  assert (HrowlenallSL : IntArray2.full words 3000 3000 dictionary |--
    “ forall index, 0 <= index < count -> Zlength (Znth index dictionary []) = 3000 ”).
  {
    unfold derivable1.
    intros heap HP index Hi.
    pose proof (Hrow_length index Hi) as Hent.
    unfold derivable1 in Hent.
    specialize (Hent heap HP).
    simpl. simpl in Hent. exact Hent.
  }
  prop_apply_p HrowlenallSL.
  Intros_p Hrowlenall.
  Exists minimums maximums (replace_Znth row 0 flags).
  split_pure_spatial.
  - cancel (IntArray2.full words 3000 3000 dictionary).
    cancel (IntArray.full minimum_letters count minimums).
    cancel (IntArray.full maximum_letters count maximums).
    cancel (IntArray.full winners count (replace_Znth row 0 flags)).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact PreH13.
    + dump_pre_spatial.
      eapply DictionaryWinnerPrefix_step__winner_semantics with (value := 0).
      * split; lia.
      * exact Hflags_len.
      * exact PreH14.
      * right. split; [reflexivity |].
        intro Hcan.
        apply PreH12.
        eapply CanRearrangeToFirst_smaller__winner_semantics.
        -- exact Hrowlenall.
        -- split; lia.
        -- exact PreH10.
        -- exact PreH8.
        -- exact PreH9.
        -- exact PreH13.
        -- exact Hcan.
Qed.

Lemma proof_of_dictionary_winners_return_wit_1_split_goal_1 : dictionary_winners_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (row = count) by lia.
  subst row.
  exact PreH9.
Qed.

Lemma proof_of_dictionary_winners_return_wit_1 : dictionary_winners_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dictionary_winners_return_wit_1_split_goal_1.
Qed.
