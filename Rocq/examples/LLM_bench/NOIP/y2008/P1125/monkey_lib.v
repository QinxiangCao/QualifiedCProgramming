From Stdlib Require Import ZArith List.
From AUXLib Require Import ListLib.
From MaxMinLib Require Import MaxMin Interface.
Import ListNotations.
Local Open Scope Z_scope.

(* Occurrences in the original character sequence, without an algorithmic table. *)
Definition LetterCount (word : list Z) (letter : Z) : Z :=
  Zlength (filter (Z.eqb letter) word).

Definition MonkeyPrime (x : Z) : Prop :=
  2 <= x /\ forall divisor, 2 <= divisor < x -> ~ (divisor | x).

(* Only letters present in the word are candidates for either extremum. *)
Definition LuckyWordSpec (word : list Z) (out : Z) : Prop :=
  exists maximum minimum,
    max_value_of_subset Z.le (fun letter => In letter word)
      (LetterCount word) maximum /\
    min_value_of_subset Z.le (fun letter => In letter word)
      (LetterCount word) minimum /\
    ((MonkeyPrime (maximum - minimum) /\ out = maximum - minimum) \/
     (~ MonkeyPrime (maximum - minimum) /\ out = 0)).

(* A mathematical extremum of the positive frequencies already considered.
   Defaults describe the empty candidate set before the first present letter. *)
Definition FrequencyExtrema (counts : list Z) (upto maximum minimum : Z) : Prop :=
  max_value_of_subset_with_default Z.le
    (fun letter => 0 <= letter < upto /\ 0 < Znth letter counts 0)
    (fun letter => Znth letter counts 0) 0 maximum /\
  min_value_of_subset_with_default Z.le
    (fun letter => 0 <= letter < upto /\ 0 < Znth letter counts 0)
    (fun letter => Znth letter counts 0) 100 minimum.

From Stdlib Require Import Lia.
Lemma letter_count_bound__frequency_result : forall word letter,
  0 <= LetterCount word letter <= Zlength word.
Proof.
  intros word letter. unfold LetterCount. induction word as [|a word IH].
  - simpl. rewrite !Zlength_nil. lia.
  - simpl. destruct (Z.eqb letter a); rewrite ?Zlength_cons; lia.
Qed.
Lemma letter_count_positive_iff__frequency_result : forall word letter,
  0 < LetterCount word letter <-> In letter word.
Proof.
  intros word letter. induction word as [|a word IH].
  - unfold LetterCount. simpl. rewrite Zlength_nil. tauto || lia.
  - unfold LetterCount in *. simpl.
    destruct (Z.eqb letter a) eqn:E.
    + apply Z.eqb_eq in E. subst a. rewrite Zlength_cons.
      pose proof (Zlength_nonneg (filter (Z.eqb letter) word)). split; auto; lia.
    + apply Z.eqb_neq in E. rewrite <- IH. split; intro H.
      * right; exact H.
      * destruct H as [H|H]; [congruence|exact H].
Qed.
Lemma word_member_ascii__frequency_result : forall word n,
  Zlength word = n ->
  (forall j, 0 <= j < n -> 97 <= Znth j word 0 <= 122) ->
  forall letter, In letter word -> 97 <= letter <= 122.
Proof.
  intros word. induction word as [|a word IH]; intros n Hlen Hb letter Hin.
  - contradiction.
  - simpl in Hin. destruct Hin as [<-|Hin].
    + specialize (Hb 0). rewrite Znth0_cons in Hb.
      apply Hb. rewrite Zlength_cons in Hlen.
      pose proof (Zlength_nonneg word). lia.
    + eapply IH; [reflexivity| |exact Hin].
      intros j Hj. specialize (Hb (j+1)).
      rewrite Znth_cons in Hb by lia.
      replace (j+1-1) with j in Hb by lia.
      apply Hb. rewrite Zlength_cons in Hlen. lia.
Qed.
Lemma frequency_extrema_result__frequency_result : forall word counts maximum minimum,
  1 <= Zlength word <= 99 ->
  (forall letter, In letter word -> 97 <= letter <= 122) ->
  Zlength counts = 26 ->
  (forall j, 0 <= j < 26 -> Znth j counts 0 = LetterCount word (j+97)) ->
  FrequencyExtrema counts 26 maximum minimum ->
  max_value_of_subset Z.le (fun letter => In letter word) (LetterCount word) maximum /\
  min_value_of_subset Z.le (fun letter => In letter word) (LetterCount word) minimum /\
  minimum <= maximum.
Proof.
  intros word counts maximum minimum Hlen Hascii Hcl Heq [Hmax Hmin].
  assert (Hto : forall a, In a word ->
    0 <= a-97 < 26 /\ 0 < Znth (a-97) counts 0 /\
    Znth (a-97) counts 0 = LetterCount word a).
  { intros a Ha. pose proof (Hascii a Ha) as Hb.
    assert (Hi: 0 <= a-97 < 26) by lia.
    pose proof (Heq (a-97) Hi) as E.
    replace (a-97+97) with a in E by lia.
    pose proof (proj2 (letter_count_positive_iff__frequency_result word a) Ha).
    repeat split; auto; lia. }
  assert (Hfrom : forall j, 0 <= j < 26 /\ 0 < Znth j counts 0 ->
    In (j+97) word /\ Znth j counts 0 = LetterCount word (j+97)).
  { intros j [Hj Hp]. pose proof (Heq j Hj) as E. split; auto.
    apply (proj1 (letter_count_positive_iff__frequency_result word (j+97))). lia. }
  assert (Hpresent : exists a, In a word).
  { destruct word as [|a word].
    - rewrite Zlength_nil in Hlen. lia.
    - exists a. left. reflexivity. }
  destruct Hpresent as [a Ha]. destruct (Hto a Ha) as [Hai [Hap Hae]].
  assert (Hmx: max_value_of_subset Z.le
    (fun j => 0 <= j < 26 /\ 0 < Znth j counts 0)
    (fun j => Znth j counts 0) maximum).
  { destruct Hmax as [[H _]|[H _]]; auto.
    specialize (H (a-97) (conj Hai Hap)). lia. }
  assert (Hmn: min_value_of_subset Z.le
    (fun j => 0 <= j < 26 /\ 0 < Znth j counts 0)
    (fun j => Znth j counts 0) minimum).
  { destruct Hmin as [[H _]|[H _]]; auto.
    specialize (H (a-97) (conj Hai Hap)).
    pose proof (letter_count_bound__frequency_result word a). lia. }
  destruct Hmx as [jx [[Hjx Hupper] Ejx]].
  destruct Hmn as [jn [[Hjn Hlower] Ejn]].
  destruct (Hfrom jx Hjx) as [Hx Ex].
  destruct (Hfrom jn Hjn) as [Hn En].
  split.
  - exists (jx+97). split; [split; [exact Hx|]|lia].
    intros b Hb. destruct (Hto b Hb) as [Hbi [Hbp Hbe]].
    specialize (Hupper (b-97) (conj Hbi Hbp)). lia.
  - split.
    + exists (jn+97). split; [split; [exact Hn|]|lia].
      intros b Hb. destruct (Hto b Hb) as [Hbi [Hbp Hbe]].
      specialize (Hlower (b-97) (conj Hbi Hbp)). lia.
    + specialize (Hlower jx Hjx). lia.
Qed.
Lemma letter_count_prefix_step__counting_transition :
  forall word i letter, 0 <= i < Zlength word ->
    LetterCount (sublist 0 (i+1) word) letter =
    LetterCount (sublist 0 i word) letter +
      (if Z.eqb letter (Znth i word 0) then 1 else 0).
Proof.
  intros word i letter Hi.
  rewrite (sublist_split 0 (i+1) i word) by lia.
  rewrite (sublist_single 0 i word) by lia.
  unfold LetterCount.
  rewrite filter_app, Zlength_app.
  simpl.
  destruct (Z.eqb letter (Znth i word 0)); reflexivity.
Qed.
Lemma frequency_extrema_empty__extrema_transition :
  forall counts, FrequencyExtrema counts 0 0 100.
Proof.
  intros counts.
  unfold FrequencyExtrema, max_value_of_subset_with_default,
    min_value_of_subset_with_default.
  split; right; split; try reflexivity;
    intros a [[Ha0 Ha1] Hapos]; lia.
Qed.
Lemma frequency_extrema_step__extrema_transition :
  forall counts i maximum minimum c,
  0 <= i -> 0 <= c <= 99 -> c = Znth i counts 0 ->
  0 <= maximum -> 1 <= minimum <= 100 ->
  FrequencyExtrema counts i maximum minimum ->
  FrequencyExtrema counts (i+1)
    (if Z.ltb 0 c then Z.max maximum c else maximum)
    (if Z.ltb 0 c then Z.min minimum c else minimum).
Proof.
  intros counts i maximum minimum c Hi Hc Ec HM Hm [Hmax Hmin].
  unfold max_value_of_subset_with_default, max_value_of_subset,
    max_object_of_subset in Hmax.
  unfold min_value_of_subset_with_default, min_value_of_subset,
    min_object_of_subset in Hmin.
  unfold FrequencyExtrema, max_value_of_subset_with_default,
    max_value_of_subset, max_object_of_subset,
    min_value_of_subset_with_default, min_value_of_subset,
    min_object_of_subset.
  change (((exists a, ((0 <= a < i /\ 0 < Znth a counts 0) /\
    (forall b, 0 <= b < i /\ 0 < Znth b counts 0 -> Znth b counts 0 <= Znth a counts 0)) /\
    Znth a counts 0 = maximum) /\ 0 <= maximum) \/
    ((forall a, 0 <= a < i /\ 0 < Znth a counts 0 -> Znth a counts 0 <= 0) /\ 0 = maximum)) in Hmax.
  change (((exists a, ((0 <= a < i /\ 0 < Znth a counts 0) /\
    (forall b, 0 <= b < i /\ 0 < Znth b counts 0 -> Znth a counts 0 <= Znth b counts 0)) /\
    Znth a counts 0 = minimum) /\ minimum <= 100) \/
    ((forall a, 0 <= a < i /\ 0 < Znth a counts 0 -> 100 <= Znth a counts 0) /\ minimum = 100)) in Hmin.
  destruct (Z.ltb 0 c) eqn:Hpos.
  - apply Z.ltb_lt in Hpos. split.
    + left. destruct (Z_le_dec maximum c) as [Hle|Hgt].
      * rewrite Z.max_r by lia. split; [|lia].
        exists i. repeat split; try lia.
        intros b [[Hb0 Hb1] Hbpos].
        destruct (Z.eq_dec b i) as [->|Hneq]; [lia|].
        destruct Hmax as [[[a [[Ha Hbound] Ea]] _]|[Hbound Emax]].
        -- specialize (Hbound b ltac:(split; [lia|exact Hbpos])). lia.
        -- specialize (Hbound b ltac:(split; [lia|exact Hbpos])). lia.
      * rewrite Z.max_l by lia. split; [|lia].
        destruct Hmax as [[[a [[Ha Hbound] Ea]] _]|[Hbound Emax]]; [|lia].
        exists a. split; [split|exact Ea].
        -- destruct Ha as [[Ha0 Ha1] Hapos]. split; [lia|exact Hapos].
        -- intros b [[Hb0 Hb1] Hbpos].
           destruct (Z.eq_dec b i) as [->|Hneq]; [lia|].
           apply Hbound. split; [lia|exact Hbpos].
    + left. destruct (Z_le_dec c minimum) as [Hle|Hgt].
      * rewrite Z.min_r by lia. split; [|lia].
        exists i. repeat split; try lia.
        intros b [[Hb0 Hb1] Hbpos].
        destruct (Z.eq_dec b i) as [->|Hneq]; [lia|].
        destruct Hmin as [[[a [[Ha Hbound] Ea]] _]|[Hbound Emin]].
        -- specialize (Hbound b ltac:(split; [lia|exact Hbpos])). lia.
        -- specialize (Hbound b ltac:(split; [lia|exact Hbpos])). lia.
      * rewrite Z.min_l by lia. split; [|lia].
        destruct Hmin as [[[a [[Ha Hbound] Ea]] _]|[Hbound Emin]]; [|lia].
        exists a. split; [split|exact Ea].
        -- destruct Ha as [[Ha0 Ha1] Hapos]. split; [lia|exact Hapos].
        -- intros b [[Hb0 Hb1] Hbpos].
           destruct (Z.eq_dec b i) as [->|Hneq]; [lia|].
           apply Hbound. split; [lia|exact Hbpos].
  - apply Z.ltb_ge in Hpos. split.
    + destruct Hmax as [[[a [[Ha Hbound] Ea]] Hdef]|[Hbound Emax]].
      * left. split; [|exact Hdef]. exists a. split; [split|exact Ea].
        -- destruct Ha as [[Ha0 Ha1] Hapos]. split; [lia|exact Hapos].
        -- intros b [[Hb0 Hb1] Hbpos].
           apply Hbound. split; [|exact Hbpos].
           destruct (Z.eq_dec b i) as [->|Hneq]; lia.
      * right. split; [|exact Emax]. intros b [[Hb0 Hb1] Hbpos].
        apply Hbound. split; [|exact Hbpos].
        destruct (Z.eq_dec b i) as [->|Hneq]; lia.
    + destruct Hmin as [[[a [[Ha Hbound] Ea]] Hdef]|[Hbound Emin]].
      * left. split; [|exact Hdef]. exists a. split; [split|exact Ea].
        -- destruct Ha as [[Ha0 Ha1] Hapos]. split; [lia|exact Hapos].
        -- intros b [[Hb0 Hb1] Hbpos].
           apply Hbound. split; [|exact Hbpos].
           destruct (Z.eq_dec b i) as [->|Hneq]; lia.
      * right. split; [|exact Emin]. intros b [[Hb0 Hb1] Hbpos].
        apply Hbound. split; [|exact Hbpos].
        destruct (Z.eq_dec b i) as [->|Hneq]; lia.
Qed.
