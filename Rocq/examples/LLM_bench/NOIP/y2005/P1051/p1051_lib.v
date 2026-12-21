From Stdlib Require Import ZArith List Bool.
From AUXLib Require Import ListLib.
From MaxMinLib Require Import MaxMin Interface.
Import ListNotations.
Local Open Scope Z_scope.

(* The five independent awards determined by one student's record. *)
Definition scholarship (final review cadre western papers : Z) : Z :=
  (if (80 <? final) && (0 <? papers) then 8000 else 0) +
  (if (85 <? final) && (80 <? review) then 4000 else 0) +
  (if 90 <? final then 2000 else 0) +
  (if (85 <? final) && (western =? 1) then 1000 else 0) +
  (if (80 <? review) && (cadre =? 1) then 850 else 0).

(* Columns 0 through 4 are final grade, class review, cadre, region, papers. *)
Definition row_scholarship (row : list Z) : Z :=
  scholarship (Znth 0 row 0) (Znth 1 row 0) (Znth 2 row 0)
              (Znth 3 row 0) (Znth 4 row 0).

(* Over rows [0, count), winner is the earliest row with the maximum
   award, and total adds the award of every row. *)
Definition ScholarshipSummary (rows : list (list Z))
    (count winner highest total : Z) : Prop :=
  let award := fun i => row_scholarship (Znth i rows []) in
  0 <= winner < count /\
  award winner = highest /\
  max_value_of_subset Z.le (fun i => 0 <= i < count) award highest /\
  (forall i, 0 <= i < winner -> award i < highest) /\
  total = sum (map row_scholarship (sublist 0 count rows)).




From Stdlib Require Import Lia.
Lemma prefix_total_step__summary_transition : forall (rows : list (list Z)) i,
  0 <= i < Zlength rows ->
  sum (map row_scholarship (sublist 0 (i + 1) rows)) =
  sum (map row_scholarship (sublist 0 i rows)) +
  row_scholarship (Znth i rows nil).
Proof.
  intros rows i Hi.
  rewrite (sublist_split 0 (i + 1) i rows) by lia.
  rewrite (sublist_single nil i rows Hi), map_app, sum_app.
  cbn [map sum fold_right].
  lia.
Qed.
Lemma single_student_summary__summary_transition : forall (rows : list (list Z)) award,
  0 < Zlength rows -> award = row_scholarship (Znth 0 rows nil) ->
  ScholarshipSummary rows 1 0 award award.
Proof.
  intros rows award Hlen ->.
  unfold ScholarshipSummary; cbn beta zeta.
  split; [lia |].
  split; [reflexivity |].
  split.
  - exists 0. split; [| reflexivity].
    unfold max_object_of_subset; split.
    + change (0 <= 0 < 1); lia.
    + intros j Hj. change (0 <= j < 1) in Hj.
      replace j with 0 by lia. apply Z.le_refl.
  - split.
    + intros j Hj. lia.
    + change (row_scholarship (Znth 0 rows nil) = sum (map row_scholarship (sublist 0 (0 + 1) rows))).
      rewrite (prefix_total_step__summary_transition rows 0) by lia.
      change (row_scholarship (Znth 0 rows nil) = 0 + row_scholarship (Znth 0 rows nil)).
      lia.
Qed.
Lemma replace_winner__summary_transition :
  forall (rows : list (list Z)) i winner highest total award,
    0 <= i < Zlength rows ->
    ScholarshipSummary rows i winner highest total ->
    award = row_scholarship (Znth i rows nil) ->
    highest < award ->
    ScholarshipSummary rows (i + 1) i award (total + award).
Proof.
  intros rows i winner highest total award Hi Hsummary Haward Hgreater.
  unfold ScholarshipSummary in *. cbn beta zeta in *.
  destruct Hsummary as [_ [_ [Hmax [_ Htotal]]]].
  destruct Hmax as [old [[_ Hle] Hold]].
  assert (Hless : forall j, 0 <= j < i ->
      row_scholarship (Znth j rows nil) < award).
  { intros j Hj. specialize (Hle j Hj).
    change (row_scholarship (Znth j rows nil) <=
      row_scholarship (Znth old rows nil)) in Hle.
    lia. }
  split; [lia |].
  split; [symmetry; exact Haward |].
  split.
  - exists i. split; [| symmetry; exact Haward].
    unfold max_object_of_subset; split.
    + change (0 <= i < i + 1); lia.
    + intros j Hj. change (0 <= j < i + 1) in Hj.
      destruct (Z.eq_dec j i) as [-> | Hne].
      * apply Z.le_refl.
      * specialize (Hless j ltac:(lia)).
        change (row_scholarship (Znth j rows nil) <= row_scholarship (Znth i rows nil)).
        lia.
  - split; [exact Hless |].
    rewrite (prefix_total_step__summary_transition rows i Hi); lia.
Qed.
Lemma keep_winner__summary_transition :
  forall (rows : list (list Z)) i winner highest total award,
    0 <= i < Zlength rows ->
    ScholarshipSummary rows i winner highest total ->
    award = row_scholarship (Znth i rows nil) ->
    award <= highest ->
    ScholarshipSummary rows (i + 1) winner highest (total + award).
Proof.
  intros rows i winner highest total award Hi Hsummary Haward Hsmaller.
  unfold ScholarshipSummary in *. cbn beta zeta in *.
  destruct Hsummary as [Hwinner [Hscore [Hmax [Hfirst Htotal]]]].
  destruct Hmax as [old [[Hrange Hle] Hold]].
  split; [lia |].
  split; [exact Hscore |].
  split.
  - exists old. split; [| exact Hold].
    unfold max_object_of_subset; split.
    + change (0 <= old < i) in Hrange.
      change (0 <= old < i + 1); lia.
    + intros j Hj. change (0 <= j < i + 1) in Hj.
      destruct (Z.eq_dec j i) as [-> | Hne].
      * change (row_scholarship (Znth i rows nil) <=
          row_scholarship (Znth old rows nil)). lia.
      * apply Hle. change (0 <= j < i); lia.
  - split; [exact Hfirst |].
    rewrite (prefix_total_step__summary_transition rows i Hi); lia.
Qed.
