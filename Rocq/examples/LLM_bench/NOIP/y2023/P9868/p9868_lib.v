From Stdlib Require Import ZArith List Sorting.Permutation.
From AUXLib Require Import ListLib.
From MaxMinLib Require Import MaxMin.
Import ListNotations.
Local Open Scope Z_scope.

(* The extremum of the active prefix of a word. A nonzero mode selects
   the maximum. The singleton occurring-letter witnesses use the same
   identity map as the generic extremum relations. *)
Definition LetterExtreme (mode : Z) (word : list Z) (width extreme : Z) : Prop :=
  if mode =? 0
  then min_value_of_subset Z.le (fun letter => In letter (sublist 0 width word))
         (fun letter => letter) extreme
  else max_value_of_subset Z.le (fun letter => In letter (sublist 0 width word))
         (fun letter => letter) extreme.

(* Summary tables contain extrema for exactly the already scanned words. *)
Definition DictionaryExtremaPrefix
    (dictionary : list (list Z)) (width : Z) (minimums maximums : list Z)
    (scanned : Z) : Prop :=
  forall row, 0 <= row < scanned ->
    LetterExtreme 0 (Znth row dictionary []) width (Znth row minimums 0) /\
    LetterExtreme 1 (Znth row dictionary []) width (Znth row maximums 0).

(* The candidate's least letter wins every comparison in the checked prefix.
   The candidate is excluded from comparison with itself. *)
Definition SmallerThanOtherMaxima
    (candidate_minimum : Z) (maximums : list Z) (candidate scanned : Z) : Prop :=
  forall other, 0 <= other < scanned -> other <> candidate ->
    candidate_minimum < Znth other maximums 0.

(* Equal-length words compare at the first position where they differ. *)
Definition WordLexBefore (width : Z) (left right : list Z) : Prop :=
  exists different, 0 <= different < width /\
    sublist 0 different left = sublist 0 different right /\
    Znth different left 0 < Znth different right 0.

(* The candidate chooses one reordering shared by all comparisons. Each
   opponent may independently choose its own reordering. *)
Definition CanRearrangeToFirst
    (dictionary : list (list Z)) (count width candidate : Z) : Prop :=
  exists rearranged, Permutation (sublist 0 width (Znth candidate dictionary [])) rearranged /\
    forall other, 0 <= other < count -> other <> candidate ->
      exists rival, Permutation (sublist 0 width (Znth other dictionary [])) rival /\
        WordLexBefore width rearranged rival.

(* A prefix of the output records the answer allowed by the swap rules. *)
Definition DictionaryWinnerPrefix
    (dictionary : list (list Z)) (count width : Z) (flags : list Z)
    (scanned : Z) : Prop :=
  forall row, 0 <= row < scanned ->
    (Znth row flags 0 = 1 /\ CanRearrangeToFirst dictionary count width row) \/
    (Znth row flags 0 = 0 /\ ~ CanRearrangeToFirst dictionary count width row).


From Stdlib Require Import Lia.
Lemma Znth_ge_Zlength__word_extrema:
  forall {A : Type} (l : list A) (i : Z) (d : A),
    i >= Zlength l -> Znth i l d = d.
Proof.
  intros A l i d Hi.
  unfold Znth.
  apply nth_overflow.
  rewrite Zlength_correct in Hi.
  lia.
Qed.
Lemma sublist_prefix_same_after__word_extrema:
  forall {A : Type} (l : list A) (width : Z),
    Zlength l <= width -> sublist 0 (width + 1) l = sublist 0 width l.
Proof.
  intros A l width Hwidth.
  unfold sublist.
  simpl.
  rewrite Zlength_correct in Hwidth.
  rewrite !firstn_all2 by lia.
  reflexivity.
Qed.
Lemma LetterExtreme_witness__word_extrema:
  forall (mode : Z) (word : list Z) (width extreme : Z),
    LetterExtreme mode word width extreme ->
    exists letter, In letter (sublist 0 width word).
Proof.
  intros mode word width extreme Hextreme.
  unfold LetterExtreme in Hextreme.
  destruct (mode =? 0).
  - unfold min_value_of_subset, min_object_of_subset in Hextreme.
    destruct Hextreme as [letter [[Hmember Hbound] Hvalue]].
    exists letter.
    change (In letter (sublist 0 width word)) in Hmember.
    exact Hmember.
  - unfold max_value_of_subset, max_object_of_subset in Hextreme.
    destruct Hextreme as [letter [[Hmember Hbound] Hvalue]].
    exists letter.
    change (In letter (sublist 0 width word)) in Hmember.
    exact Hmember.
Qed.
Lemma LetterExtreme_same_prefix__word_extrema:
  forall (mode : Z) (word : list Z) (width next_width extreme : Z),
    sublist 0 next_width word = sublist 0 width word ->
    LetterExtreme mode word width extreme ->
    LetterExtreme mode word next_width extreme.
Proof.
  intros mode word width next_width extreme Hprefix Hextreme.
  unfold LetterExtreme in Hextreme |- *.
  destruct (mode =? 0).
  - unfold min_value_of_subset, min_object_of_subset in Hextreme |- *.
    destruct Hextreme as [letter [[Hmember Hbound] Hvalue]].
    exists letter.
    split.
    + split.
      * change (In letter (sublist 0 next_width word)).
        rewrite Hprefix.
        change (In letter (sublist 0 width word)) in Hmember.
        exact Hmember.
      * intros other Hother.
        change (In other (sublist 0 next_width word)) in Hother.
        rewrite Hprefix in Hother.
        specialize (Hbound other).
        change (In other (sublist 0 width word) -> letter <= other) in Hbound.
        apply Hbound in Hother.
        lia.
    + exact Hvalue.
  - unfold max_value_of_subset, max_object_of_subset in Hextreme |- *.
    destruct Hextreme as [letter [[Hmember Hbound] Hvalue]].
    exists letter.
    split.
    + split.
      * change (In letter (sublist 0 next_width word)).
        rewrite Hprefix.
        change (In letter (sublist 0 width word)) in Hmember.
        exact Hmember.
      * intros other Hother.
        change (In other (sublist 0 next_width word)) in Hother.
        rewrite Hprefix in Hother.
        specialize (Hbound other).
        change (In other (sublist 0 width word) -> other <= letter) in Hbound.
        apply Hbound in Hother.
        lia.
    + exact Hvalue.
Qed.
Lemma LetterExtreme_min_parts__word_extrema:
  forall (word : list Z) (width extreme : Z),
    LetterExtreme 0 word width extreme ->
    exists letter,
      In letter (sublist 0 width word) /\
      letter = extreme /\
      forall other, In other (sublist 0 width word) -> extreme <= other.
Proof.
  intros word width extreme Hextreme.
  unfold LetterExtreme in Hextreme.
  cbn in Hextreme.
  unfold min_value_of_subset, min_object_of_subset in Hextreme.
  destruct Hextreme as [letter [[Hmember Hbound] Hvalue]].
  exists letter.
  split.
  - change (In letter (sublist 0 width word)) in Hmember.
    exact Hmember.
  - split.
    + exact Hvalue.
    + intros other Hother.
      specialize (Hbound other).
      change (In other (sublist 0 width word) -> letter <= other) in Hbound.
      apply Hbound in Hother.
      lia.
Qed.
Lemma LetterExtreme_max_parts__word_extrema:
  forall (mode : Z) (word : list Z) (width extreme : Z),
    mode <> 0 ->
    LetterExtreme mode word width extreme ->
    exists letter,
      In letter (sublist 0 width word) /\
      letter = extreme /\
      forall other, In other (sublist 0 width word) -> other <= extreme.
Proof.
  intros mode word width extreme Hmode Hextreme.
  unfold LetterExtreme in Hextreme.
  assert (Hmode_bool : (mode =? 0) = false) by (apply Z.eqb_neq; exact Hmode).
  rewrite Hmode_bool in Hextreme.
  cbn in Hextreme.
  unfold max_value_of_subset, max_object_of_subset in Hextreme.
  destruct Hextreme as [letter [[Hmember Hbound] Hvalue]].
  exists letter.
  split.
  - change (In letter (sublist 0 width word)) in Hmember.
    exact Hmember.
  - split.
    + exact Hvalue.
    + intros other Hother.
      specialize (Hbound other).
      change (In other (sublist 0 width word) -> other <= letter) in Hbound.
      apply Hbound in Hother.
      lia.
Qed.
Lemma LetterExtreme_singleton__word_extrema:
  forall (mode : Z) (word : list Z),
    0 < Zlength word ->
    LetterExtreme mode word 1 (Znth 0 word 0).
Proof.
  intros mode word Hlength.
  assert (Hsingle : sublist 0 1 word = [Znth 0 word 0]) by
    (replace 1 with (0 + 1) by lia;
     apply sublist_single;
     lia).
  unfold LetterExtreme.
  destruct (mode =? 0).
  - unfold min_value_of_subset, min_object_of_subset.
    exists (Znth 0 word 0).
    split.
    + split.
      * change (In (Znth 0 word 0) (sublist 0 1 word)).
        rewrite Hsingle.
        left.
        reflexivity.
      * intros other Hother.
        change (In other (sublist 0 1 word)) in Hother.
        rewrite Hsingle in Hother.
        destruct Hother as [Hother | Hother]; [subst; lia | contradiction].
    + reflexivity.
  - unfold max_value_of_subset, max_object_of_subset.
    exists (Znth 0 word 0).
    split.
    + split.
      * change (In (Znth 0 word 0) (sublist 0 1 word)).
        rewrite Hsingle.
        left.
        reflexivity.
      * intros other Hother.
        change (In other (sublist 0 1 word)) in Hother.
        rewrite Hsingle in Hother.
        destruct Hother as [Hother | Hother]; [subst; lia | contradiction].
    + reflexivity.
Qed.
Lemma LetterExtreme_min_step_new__word_extrema:
  forall (word : list Z) (column old : Z),
    0 <= column ->
    column < Zlength word ->
    LetterExtreme 0 word column old ->
    Znth column word 0 < old ->
    LetterExtreme 0 word (column + 1) (Znth column word 0).
Proof.
  intros word column old Hcolumn Hinside Hextreme Hbranch.
  destruct (LetterExtreme_min_parts__word_extrema word column old Hextreme)
    as [letter [Hmember [Hvalue Hbound]]].
  assert (Hprefix : sublist 0 (column + 1) word =
      sublist 0 column word ++ [Znth column word 0]) by
    (rewrite (sublist_split 0 (column + 1) column word) by lia;
     rewrite (sublist_single 0 column word) by lia;
     reflexivity).
  unfold LetterExtreme.
  cbn.
  unfold min_value_of_subset, min_object_of_subset.
  exists (Znth column word 0).
  split.
  + split.
    * change (In (Znth column word 0) (sublist 0 (column + 1) word)).
      rewrite Hprefix.
      apply in_app_iff.
      right.
      left.
      reflexivity.
    * intros other Hother.
      change (In other (sublist 0 (column + 1) word)) in Hother.
      rewrite Hprefix in Hother.
      apply in_app_iff in Hother.
      destruct Hother as [Hother | Hother].
      -- apply Hbound in Hother.
         lia.
      -- destruct Hother as [Hother | Hother]; [subst; lia | contradiction].
  + reflexivity.
Qed.
Lemma LetterExtreme_min_step_keep__word_extrema:
  forall (word : list Z) (column old : Z),
    0 <= column ->
    LetterExtreme 0 word column old ->
    old <= Znth column word 0 ->
    LetterExtreme 0 word (column + 1) old.
Proof.
  intros word column old Hcolumn Hextreme Hbranch.
  destruct (Z_le_gt_dec (Zlength word) column) as [Hpast | Hinside].
  - apply LetterExtreme_same_prefix__word_extrema with (width := column).
    + apply sublist_prefix_same_after__word_extrema.
      exact Hpast.
    + exact Hextreme.
  - destruct (LetterExtreme_min_parts__word_extrema word column old Hextreme)
      as [letter [Hmember [Hvalue Hbound]]].
    assert (Hprefix : sublist 0 (column + 1) word =
        sublist 0 column word ++ [Znth column word 0]) by
      (rewrite (sublist_split 0 (column + 1) column word) by lia;
       rewrite (sublist_single 0 column word) by lia;
       reflexivity).
    unfold LetterExtreme.
    cbn.
    unfold min_value_of_subset, min_object_of_subset.
    exists letter.
    split.
    + split.
      * change (In letter (sublist 0 (column + 1) word)).
        rewrite Hprefix.
        apply in_app_iff.
        left.
        exact Hmember.
      * intros other Hother.
        change (In other (sublist 0 (column + 1) word)) in Hother.
        rewrite Hprefix in Hother.
        apply in_app_iff in Hother.
        destruct Hother as [Hother | Hother].
        -- apply Hbound in Hother.
           lia.
        -- destruct Hother as [Hother | Hother]; [subst; lia | contradiction].
    + exact Hvalue.
Qed.
Lemma LetterExtreme_max_step_new__word_extrema:
  forall (mode : Z) (word : list Z) (column old : Z),
    0 <= column ->
    column < Zlength word ->
    mode <> 0 ->
    LetterExtreme mode word column old ->
    old < Znth column word 0 ->
    LetterExtreme mode word (column + 1) (Znth column word 0).
Proof.
  intros mode word column old Hcolumn Hinside Hmode Hextreme Hbranch.
  destruct (LetterExtreme_max_parts__word_extrema mode word column old Hmode Hextreme)
    as [letter [Hmember [Hvalue Hbound]]].
  assert (Hprefix : sublist 0 (column + 1) word =
      sublist 0 column word ++ [Znth column word 0]) by
    (rewrite (sublist_split 0 (column + 1) column word) by lia;
     rewrite (sublist_single 0 column word) by lia;
     reflexivity).
  assert (Hmode_bool : (mode =? 0) = false) by (apply Z.eqb_neq; exact Hmode).
  unfold LetterExtreme.
  rewrite Hmode_bool.
  cbn.
  unfold max_value_of_subset, max_object_of_subset.
  exists (Znth column word 0).
  split.
  + split.
    * change (In (Znth column word 0) (sublist 0 (column + 1) word)).
      rewrite Hprefix.
      apply in_app_iff.
      right.
      left.
      reflexivity.
    * intros other Hother.
      change (In other (sublist 0 (column + 1) word)) in Hother.
      rewrite Hprefix in Hother.
      apply in_app_iff in Hother.
      destruct Hother as [Hother | Hother].
      -- apply Hbound in Hother.
         lia.
      -- destruct Hother as [Hother | Hother]; [subst; lia | contradiction].
  + reflexivity.
Qed.
Lemma LetterExtreme_max_step_keep__word_extrema:
  forall (mode : Z) (word : list Z) (column old : Z),
    0 <= column ->
    mode <> 0 ->
    LetterExtreme mode word column old ->
    Znth column word 0 <= old ->
    LetterExtreme mode word (column + 1) old.
Proof.
  intros mode word column old Hcolumn Hmode Hextreme Hbranch.
  destruct (Z_le_gt_dec (Zlength word) column) as [Hpast | Hinside].
  - apply LetterExtreme_same_prefix__word_extrema with (width := column).
    + apply sublist_prefix_same_after__word_extrema.
      exact Hpast.
    + exact Hextreme.
  - destruct (LetterExtreme_max_parts__word_extrema mode word column old Hmode Hextreme)
      as [letter [Hmember [Hvalue Hbound]]].
    assert (Hprefix : sublist 0 (column + 1) word =
        sublist 0 column word ++ [Znth column word 0]) by
      (rewrite (sublist_split 0 (column + 1) column word) by lia;
       rewrite (sublist_single 0 column word) by lia;
       reflexivity).
    assert (Hmode_bool : (mode =? 0) = false) by (apply Z.eqb_neq; exact Hmode).
    unfold LetterExtreme.
    rewrite Hmode_bool.
    cbn.
    unfold max_value_of_subset, max_object_of_subset.
    exists letter.
    split.
    + split.
      * change (In letter (sublist 0 (column + 1) word)).
        rewrite Hprefix.
        apply in_app_iff.
        left.
        exact Hmember.
      * intros other Hother.
        change (In other (sublist 0 (column + 1) word)) in Hother.
        rewrite Hprefix in Hother.
        apply in_app_iff in Hother.
        destruct Hother as [Hother | Hother].
        -- apply Hbound in Hother.
           lia.
        -- destruct Hother as [Hother | Hother]; [subst; lia | contradiction].
    + exact Hvalue.
Qed.
Lemma Znth_In__winner_semantics : forall {A : Type} (l : list A) (d : A) (i : Z),
  0 <= i < Zlength l -> In (Znth i l d) l.
Proof.
  intros. unfold Znth. apply nth_In.
  rewrite Zlength_correct in H. lia.
Qed.
Lemma Permutation_Zlength__winner_semantics : forall {A : Type} (l1 l2 : list A),
  Permutation l1 l2 -> Zlength l1 = Zlength l2.
Proof.
  intros. rewrite !Zlength_correct. rewrite (Permutation_length H). reflexivity.
Qed.
Lemma Permutation_to_head__winner_semantics : forall {A : Type} (l : list A) (x : A),
  In x l -> exists rest, Permutation l (x :: rest).
Proof.
  intros. apply in_split in H.
  destruct H as [before [after Heq]]. subst.
  exists (before ++ after). symmetry. apply Permutation_middle.
Qed.
Lemma LetterExtreme_minimum__winner_semantics : forall (word : list Z) (width extreme : Z),
  LetterExtreme 0 word width extreme ->
  exists letter, In letter (sublist 0 width word) /\
    letter = extreme /\
    forall other, In other (sublist 0 width word) -> extreme <= other.
Proof.
  intros. unfold LetterExtreme in H. simpl in H.
  destruct H as [letter [[Hin Hmin] Heq]].
  exists letter. repeat split; auto.
  intros other Hother. rewrite <- Heq. apply Hmin. exact Hother.
Qed.
Lemma LetterExtreme_maximum__winner_semantics : forall (word : list Z) (width extreme : Z),
  LetterExtreme 1 word width extreme ->
  exists letter, In letter (sublist 0 width word) /\
    letter = extreme /\
    forall other, In other (sublist 0 width word) -> other <= extreme.
Proof.
  intros. unfold LetterExtreme in H. simpl in H.
  destruct H as [letter [[Hin Hmax] Heq]].
  exists letter. repeat split; auto.
  intros other Hother. rewrite <- Heq. apply Hmax. exact Hother.
Qed.
Lemma CanRearrangeToFirst_of_smaller__winner_semantics :
  forall (dictionary : list (list Z)) (count width row candidate_minimum : Z)
    (minimums maximums : list Z),
  0 <= row < count ->
  1 <= width ->
  candidate_minimum = Znth row minimums 0 ->
  DictionaryExtremaPrefix dictionary width minimums maximums count ->
  SmallerThanOtherMaxima candidate_minimum maximums row count ->
  CanRearrangeToFirst dictionary count width row.
Proof.
  intros dictionary count width row candidate_minimum minimums maximums
    Hrow Hwidthpos Hcandidate Hext Hsmall.
  pose proof (Hext row Hrow) as [Hminrow _].
  apply LetterExtreme_minimum__winner_semantics in Hminrow.
  destruct Hminrow as [candidate_letter [Hcandidate_in [Hcandidate_eq Hcandidate_le]]].
  destruct (Permutation_to_head__winner_semantics _ _ Hcandidate_in) as [rearranged Hperm].
  exists (candidate_letter :: rearranged). split; auto.
  intros other Hother Hneq.
  pose proof (Hext other Hother) as [_ Hmaxother].
  apply LetterExtreme_maximum__winner_semantics in Hmaxother.
  destruct Hmaxother as [rival_letter [Hrival_in [Hrival_eq Hrival_le]]].
  destruct (Permutation_to_head__winner_semantics _ _ Hrival_in) as [rival Hrival_perm].
  exists (rival_letter :: rival). split; auto.
  unfold WordLexBefore.
  exists 0. split; [lia |]. split; [simpl; reflexivity |].
  change (candidate_letter < rival_letter).
  pose proof (Hsmall other Hother Hneq) as Hlt.
  lia.
Qed.
Lemma CanRearrangeToFirst_smaller__winner_semantics :
  forall (dictionary : list (list Z)) (count width row candidate_minimum : Z)
    (minimums maximums : list Z),
  (forall index, 0 <= index < count -> Zlength (Znth index dictionary []) = 3000) ->
  0 <= row < count ->
  candidate_minimum = Znth row minimums 0 ->
  1 <= width -> width <= 3000 ->
  DictionaryExtremaPrefix dictionary width minimums maximums count ->
  CanRearrangeToFirst dictionary count width row ->
  SmallerThanOtherMaxima candidate_minimum maximums row count.
Proof.
  intros dictionary count width row candidate_minimum minimums maximums
    Hrowlen Hrow Hcandidate Hwidthpos Hwidthbound Hext Hcan.
  unfold SmallerThanOtherMaxima.
  intros other Hother Hneq.
  destruct Hcan as [rearranged [Hperm Hcomparisons]].
  pose proof (Hcomparisons other Hother Hneq) as [rival [Hrival_perm Hlex]].
  destruct Hlex as [different [Hdifferent [Hprefix_equal Hletter_lt]]].
  assert (Hcandidate_word_len :
    Zlength (sublist 0 width (Znth row dictionary [])) = width).
  { apply Zlength_sublist0. split; [lia |]. rewrite Hrowlen by lia. lia. }
  assert (Hrival_word_len :
    Zlength (sublist 0 width (Znth other dictionary [])) = width).
  { apply Zlength_sublist0. split; [lia |]. rewrite Hrowlen by lia. lia. }
  assert (Hrearranged_len : Zlength rearranged = width).
  { pose proof (Permutation_Zlength__winner_semantics _ _ Hperm) as Hlen;
    rewrite Hcandidate_word_len in Hlen; lia. }
  assert (Hrival_len : Zlength rival = width).
  { pose proof (Permutation_Zlength__winner_semantics _ _ Hrival_perm) as Hlen;
    rewrite Hrival_word_len in Hlen; lia. }
  assert (Hleft_in_rearranged : In (Znth different rearranged 0) rearranged).
  { apply Znth_In__winner_semantics. rewrite Hrearranged_len. exact Hdifferent. }
  assert (Hright_in_rival : In (Znth different rival 0) rival).
  { apply Znth_In__winner_semantics. rewrite Hrival_len. exact Hdifferent. }
  assert (Hleft_in_word :
    In (Znth different rearranged 0)
      (sublist 0 width (Znth row dictionary []))).
  { eapply Permutation_in; [apply Permutation_sym; exact Hperm | exact Hleft_in_rearranged]. }
  assert (Hright_in_word :
    In (Znth different rival 0)
      (sublist 0 width (Znth other dictionary []))).
  { eapply Permutation_in; [apply Permutation_sym; exact Hrival_perm | exact Hright_in_rival]. }
  pose proof (Hext row Hrow) as [Hminrow _].
  apply LetterExtreme_minimum__winner_semantics in Hminrow.
  destruct Hminrow as [_ [_ [_ Hmin_le]]].
  pose proof (Hext other Hother) as [_ Hmaxother].
  apply LetterExtreme_maximum__winner_semantics in Hmaxother.
  destruct Hmaxother as [_ [_ [_ Hmax_le]]].
  assert (Hleft_bound : candidate_minimum <= Znth different rearranged 0).
  { rewrite Hcandidate. apply Hmin_le. exact Hleft_in_word. }
  assert (Hright_bound : Znth different rival 0 <= Znth other maximums 0).
  { apply Hmax_le. exact Hright_in_word. }
  lia.
Qed.
Lemma DictionaryWinnerPrefix_step__winner_semantics :
  forall (dictionary : list (list Z)) (count width : Z) (flags : list Z)
    (row value : Z),
  0 <= row < count ->
  Zlength flags = count ->
  DictionaryWinnerPrefix dictionary count width flags row ->
  ((value = 1 /\ CanRearrangeToFirst dictionary count width row) \/
   (value = 0 /\ ~ CanRearrangeToFirst dictionary count width row)) ->
  DictionaryWinnerPrefix dictionary count width (replace_Znth row value flags) (row + 1).
Proof.
  intros dictionary count width flags row value Hrow Hflags Hold Hcurrent.
  unfold DictionaryWinnerPrefix in *.
  intros index Hindex.
  destruct (Z.eq_dec index row) as [Heq | Hneq].
  - subst index. rewrite Znth_replace_Znth_Same by lia. exact Hcurrent.
  - rewrite Znth_replace_Znth_Diff by lia.
    apply Hold. lia.
Qed.
