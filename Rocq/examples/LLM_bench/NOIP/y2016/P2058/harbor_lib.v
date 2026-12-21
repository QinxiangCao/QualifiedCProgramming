From Stdlib Require Import ZArith List.
From AUXLib Require Export ListLib MonotonicList.
From SumLib Require Import Sum ZRange ListMember.
Import ListNotations.
Local Open Scope Z_scope.

(** The number of distinct countries represented by the selected passenger
    interval.  The finite domain is the actual input list, not the entire
    nationality alphabet. *)
Definition CountryCount (countries : list Z) (lo hi : Z) : Z :=
  @Sum.sum Z (fun c => In c (sublist lo hi countries))
    (finite_list_member Z.eq_dec (sublist lo hi countries)) (fun _ => 1).

(** Original problem semantics: countries of passengers whose actual arrival
    time lies in the left-open 24-hour interval ending at [now]. *)
Definition RecentCountryCount (arrival countries : list Z) (now : Z) : Z :=
  let recent := fun c =>
    exists p, 0 <= p < Zlength countries /\
      now - 86400 < Znth p arrival 0 <= now /\ Znth p countries 0 = c in
  @Sum.sum Z
    (fun c => In c countries /\ recent c)
    (finite_list_member' Z.eq_dec countries recent)
    (fun _ => 1).

(** One shared output relation, also used for an already produced prefix. *)
Definition HarborAnswers
    (ship_times arrival countries out : list Z) (done : Z) : Prop :=
  forall b, 0 <= b < done ->
    Znth b out 0 = RecentCountryCount arrival countries (Znth b ship_times 0).

(** Exact multiplicities of the active passenger interval. *)
Definition WindowFrequencies
    (countries frequencies : list Z) (lo hi : Z) : Prop :=
  forall c, 0 <= c <= 100000 ->
    Znth c frequencies 0 =
      Sum.sum (fun p => lo <= p < hi)
        (fun p => if Z.eq_dec (Znth p countries 0) c then 1 else 0).

(** Abstract summary of the active passenger queue: the same interval supplies
    both its exact nationality histogram and its number of distinct countries.
    Bounds, expiry conditions and spatial ownership remain with the caller;
    in particular this summary also describes the insertion/removal phases. *)
Definition CountryWindow
    (countries frequencies : list Z) (lo hi distinct : Z) : Prop :=
  WindowFrequencies countries frequencies lo hi /\
  distinct = CountryCount countries lo hi.

(** Valid flattened representation.  The last two clauses express both each
    boat's passenger block and the equivalent chronological prefix boundary;
    both hold for every valid input, including empty boats. *)
Definition Pre (n total : Z)
    (ship_times ends arrival countries : list Z) : Prop :=
  1 <= n <= 100000 /\ 0 <= total <= 300000 /\
  Zlength ship_times = n /\ Zlength ends = n + 1 /\
  Zlength arrival = total /\ Zlength countries = total /\
  Forall (fun t => 1 <= t <= 1000000000) ship_times /\
  Forall (fun t => 1 <= t <= 1000000000) arrival /\
  Forall (fun c => 1 <= c <= 100000) countries /\
  Forall (fun e => 0 <= e <= total) ends /\
  mono_inc ship_times /\ mono_nondec ends /\ mono_nondec arrival /\
  Znth 0 ends 0 = 0 /\ Znth n ends 0 = total /\
  (forall b p, 0 <= b < n ->
    Znth b ends 0 <= p < Znth (b + 1) ends 0 ->
    Znth p arrival 0 = Znth b ship_times 0) /\
  (forall b p, 0 <= b < n -> 0 <= p < total ->
    (p < Znth (b + 1) ends 0 <-> Znth p arrival 0 <= Znth b ship_times 0)).

Definition Spec
    (ship_times arrival countries out : list Z) : Prop :=
  Zlength out = Zlength ship_times /\
  HarborAnswers ship_times arrival countries out (Zlength ship_times).

From Stdlib Require Import Lia Sorting.Permutation.
Lemma ones_length__append (xs : list Z) :
  fold_right (fun (_ : Z) acc => 1 + acc) 0 xs = Zlength xs.
Proof.
  induction xs as [|x xs IH].
  - reflexivity.
  - change (1 + fold_right (fun (_ : Z) acc => 1 + acc) 0 xs = Zlength (x::xs)).
    rewrite IH, Zlength_cons. lia.
Qed.
Lemma country_count_length__append co lo hi :
  CountryCount co lo hi = Zlength (nodup Z.eq_dec (sublist lo hi co)).
Proof.
  unfold CountryCount, Sum.sum.
  change (fold_right (fun (_ : Z) acc => 1 + acc) 0
    (nodup Z.eq_dec (sublist lo hi co)) =
    Zlength (nodup Z.eq_dec (sublist lo hi co))).
  apply ones_length__append.
Qed.
Lemma sublist_member_iff__append co lo hi c :
  0 <= lo <= hi -> hi <= Zlength co ->
  (In c (sublist lo hi co) <->
   exists p, lo <= p < hi /\ Znth p co 0 = c).
Proof.
  intros Hlo Hhi. split.
  - intros Hin. apply (In_nth _ _ 0) in Hin.
    destruct Hin as [i [Hi Hval]].
    exists (Z.of_nat i + lo). split.
    + pose proof (Zlength_sublist lo hi co (conj Hlo Hhi)).
      rewrite Zlength_correct in H. lia.
    + rewrite <- (Znth_sublist 0 lo (Z.of_nat i) hi co) by
        (pose proof (Zlength_sublist lo hi co (conj Hlo Hhi));
         rewrite Zlength_correct in *; lia).
      unfold Znth. now rewrite Nat2Z.id.
  - intros [p [Hp Hval]].
    replace c with (Znth (p-lo) (sublist lo hi co) 0).
    + unfold Znth. apply nth_In.
      pose proof (Zlength_sublist lo hi co (conj Hlo Hhi)).
      rewrite Zlength_correct in H. lia.
    + rewrite Znth_sublist by lia.
      replace (p-lo+lo) with p by lia. exact Hval.
Qed.
Lemma frequency_membership__append co fl lo hi c :
  0 <= lo <= hi -> hi <= Zlength co -> 0 <= c <= 100000 ->
  WindowFrequencies co fl lo hi ->
  (Znth c fl 0 = 0 <-> ~ In c (sublist lo hi co)).
Proof.
  intros Hlo Hhi Hc Hwf. rewrite (Hwf c Hc).
  split.
  - intros Hzero Hin.
    apply (proj1 (sublist_member_iff__append co lo hi c Hlo Hhi)) in Hin.
    destruct Hin as [p [Hp Hval]].
    assert (Hnonneg : forall q, lo <= q < hi ->
      0 <= (if Z.eq_dec (Znth q co 0) c then 1 else 0)).
    { intros q Hq. destruct (Z.eq_dec (Znth q co 0) c); lia. }
    pose proof (Sum.sum_nonneg_eq_zero_elim
      (fun p => lo <= p < hi)
      (fun p => if Z.eq_dec (Znth p co 0) c then 1 else 0)
      Hnonneg
      Hzero p Hp) as He.
    change ((if Z.eq_dec (Znth p co 0) c then 1 else 0) = 0) in He.
    destruct (Z.eq_dec (Znth p co 0) c); [lia|contradiction].
  - intros Hnot. apply sum_Z_range_eq_zero. intros p Hp.
    destruct (Z.eq_dec (Znth p co 0) c) as [He|He]; auto.
    exfalso. apply Hnot.
    apply (proj2 (sublist_member_iff__append co lo hi c Hlo Hhi)).
    exists p. auto.
Qed.
Lemma nodup_snoc_length__append (xs : list Z) x :
  Zlength (nodup Z.eq_dec (xs ++ [x])) =
  Zlength (nodup Z.eq_dec xs) + (if in_dec Z.eq_dec x xs then 0 else 1).
Proof.
  destruct (in_dec Z.eq_dec x xs) as [Hin|Hnot].
  - assert (Hp : Permutation (nodup Z.eq_dec (xs ++ [x])) (nodup Z.eq_dec xs)).
    { apply NoDup_Permutation; try apply NoDup_nodup.
      intros c. rewrite !nodup_In, in_app_iff. simpl.
      split; intros H; intuition subst; auto. }
    pose proof (Permutation_length Hp).
    rewrite !Zlength_correct. lia.
  - assert (Hp : Permutation (nodup Z.eq_dec (xs ++ [x]))
        (x :: nodup Z.eq_dec xs)).
    { apply NoDup_Permutation.
      - apply NoDup_nodup.
      - constructor.
        + intro H. apply Hnot. now apply nodup_In in H.
        + apply NoDup_nodup.
      - intros c. rewrite nodup_In, in_app_iff. simpl.
        rewrite nodup_In. intuition. }
    pose proof (Permutation_length Hp).
    rewrite !Zlength_correct. simpl in H. lia.
Qed.
Lemma country_count_append__append co lo hi :
  0 <= lo <= hi -> hi < Zlength co ->
  CountryCount co lo (hi+1) = CountryCount co lo hi +
    (if in_dec Z.eq_dec (Znth hi co 0) (sublist lo hi co) then 0 else 1).
Proof.
  intros Hlo Hhi. rewrite !country_count_length__append.
  rewrite (sublist_split lo (hi+1) hi co) by lia.
  rewrite (sublist_single 0 hi co) by lia.
  apply nodup_snoc_length__append.
Qed.
Lemma window_append__append co fl lo hi c :
  0 <= lo <= hi -> hi < Zlength co ->
  Zlength fl = 100001 -> 0 <= c <= 100000 ->
  c = Znth hi co 0 -> WindowFrequencies co fl lo hi ->
  WindowFrequencies co (replace_Znth c (Znth c fl 0 + 1) fl) lo (hi+1).
Proof.
  intros Hlo Hhi Hlen Hc Hval Hwf j Hj.
  rewrite sum_Z_range_extend_right by lia.
  destruct (Z.eq_dec c j) as [He|He].
  - subst j. rewrite Znth_replace_Znth_Same by lia.
    rewrite <- Hval. destruct (Z.eq_dec c c); [|contradiction].
    rewrite <- (Hwf c Hc). reflexivity.
  - rewrite Znth_replace_Znth_Diff by lia.
    rewrite <- Hval. destruct (Z.eq_dec c j); [contradiction|].
    rewrite <- (Hwf j Hj). lia.
Qed.
Lemma frequency_bounds_increment__append fl c lo hi :
  Zlength fl = 100001 -> 0 <= c <= 100000 ->
  (forall j, 0 <= j <= 100000 -> 0 <= Znth j fl 0 <= hi-lo) ->
  forall j, 0 <= j <= 100000 ->
  0 <= Znth j (replace_Znth c (Znth c fl 0 + 1) fl) 0 <= hi+1-lo.
Proof.
  intros Hlen Hc Hb j Hj. destruct (Z.eq_dec c j) as [He|He].
  - subst j. rewrite Znth_replace_Znth_Same by lia.
    specialize (Hb c Hc). lia.
  - rewrite Znth_replace_Znth_Diff by lia.
    specialize (Hb j Hj). lia.
Qed.
Lemma country_count_frequency_append__append co fl lo hi c :
  0 <= lo <= hi -> hi < Zlength co -> 0 <= c <= 100000 ->
  c = Znth hi co 0 -> WindowFrequencies co fl lo hi ->
  CountryCount co lo (hi+1) = CountryCount co lo hi +
    (if Z.eq_dec (Znth c fl 0) 0 then 1 else 0).
Proof.
  intros Hlo Hhi Hc Hval Hwf.
  rewrite (country_count_append__append co lo hi Hlo Hhi), <- Hval.
  pose proof (frequency_membership__append co fl lo hi c Hlo
    ltac:(lia) Hc Hwf) as Hmem.
  destruct (in_dec Z.eq_dec c (sublist lo hi co)) as [Hin|Hnot];
  destruct (Z.eq_dec (Znth c fl 0) 0) as [Hz|Hz]; try lia.
  - exfalso. exact (proj1 Hmem Hz Hin).
  - exfalso. exact (Hz (proj2 Hmem Hnot)).
Qed.
Lemma country_count_card__remove : forall co lo hi,
  CountryCount co lo hi = Zlength (nodup Z.eq_dec (sublist lo hi co)).
Proof.
  intros co lo hi. unfold CountryCount, Sum.sum.
  cbn [finite_list_member enum].
  induction (nodup Z.eq_dec (sublist lo hi co)) as [|x xs IH].
  - reflexivity.
  - cbn [fold_right]. rewrite Zlength_cons. lia.
Qed.
Lemma nodup_length__remove : forall l : list Z,
  Zlength (nodup Z.eq_dec l) <= Zlength l.
Proof.
  induction l as [|a l IH]; cbn [nodup].
  - reflexivity.
  - destruct (in_dec Z.eq_dec a l); rewrite Zlength_cons;
      try rewrite Zlength_cons; lia.
Qed.
Lemma country_count_bounds__remove : forall co lo hi,
  0 <= lo <= hi -> hi <= Zlength co ->
  0 <= CountryCount co lo hi <= hi - lo.
Proof.
  intros co lo hi Hlo Hhi. rewrite country_count_card__remove.
  pose proof (Zlength_nonneg (nodup Z.eq_dec (sublist lo hi co))).
  pose proof (nodup_length__remove (sublist lo hi co)).
  rewrite Zlength_sublist in * by lia. lia.
Qed.
Lemma in_window__remove : forall co lo hi c,
  0 <= lo <= hi -> hi <= Zlength co ->
  (In c (sublist lo hi co) <->
   exists p, lo <= p < hi /\ Znth p co 0 = c).
Proof.
  intros co lo hi c Hlo Hhi. split.
  - intros Hin. apply In_nth with (d := 0) in Hin.
    destruct Hin as [i [Hi Heq]].
    assert (Hrange : 0 <= Z.of_nat i < hi - lo).
    { rewrite sublist_length in Hi by lia. lia. }
    assert (Hget : Znth (Z.of_nat i) (sublist lo hi co) 0 = c).
    { unfold Znth. rewrite Nat2Z.id. exact Heq. }
    rewrite Znth_sublist in Hget by lia.
    exists (Z.of_nat i + lo). split; [lia | exact Hget].
  - intros [p [Hp Heq]].
    pose proof (Znth_In_Zlength (sublist lo hi co) 0 (p - lo)) as Hin.
    rewrite Zlength_sublist in Hin by lia.
    specialize (Hin ltac:(lia)).
    rewrite Znth_sublist in Hin by lia.
    replace (p - lo + lo) with p in Hin by lia.
    rewrite Heq in Hin. exact Hin.
Qed.
Lemma frequency_membership__remove : forall co fl lo hi c,
  0 <= lo <= hi -> hi <= Zlength co -> 0 <= c <= 100000 ->
  WindowFrequencies co fl lo hi ->
  (Znth c fl 0 = 0 <-> ~ In c (sublist lo hi co)).
Proof.
  intros co fl lo hi c Hlo Hhi Hc Hwf.
  specialize (Hwf c Hc). rewrite Hwf. split.
  - intros Hz Hin.
    apply (proj1 (in_window__remove co lo hi c Hlo Hhi)) in Hin.
    destruct Hin as [p [Hp Heq]].
    assert (Hnonneg : forall q, lo <= q < hi ->
      0 <= (if Z.eq_dec (Znth q co 0) c then 1 else 0)).
    { intros q Hq. destruct (Z.eq_dec (Znth q co 0) c); lia. }
    pose proof (sum_nonneg_eq_zero_elim
      (fun p => lo <= p < hi)
      (fun p => if Z.eq_dec (Znth p co 0) c then 1 else 0)
      Hnonneg
      Hz p Hp) as Hbad.
    change ((if Z.eq_dec (Znth p co 0) c then 1 else 0) = 0) in Hbad.
    destruct (Z.eq_dec (Znth p co 0) c); lia.
  - intros Hnot. apply sum_Z_range_eq_zero. intros p Hp.
    destruct (Z.eq_dec (Znth p co 0) c) as [Heq|Hneq]; [|reflexivity].
    exfalso. apply Hnot. apply (proj2 (in_window__remove co lo hi c Hlo Hhi)).
    exists p. auto.
Qed.
Lemma window_bounds__remove : forall co fl lo hi,
  lo <= hi -> WindowFrequencies co fl lo hi ->
  forall c, 0 <= c <= 100000 -> 0 <= Znth c fl 0 <= hi - lo.
Proof.
  intros co fl lo hi Hrange Hwf c Hc. rewrite (Hwf c Hc).
  assert (Hall : forall p, lo <= p < hi ->
    0 <= (if Z.eq_dec (Znth p co 0) c then 1 else 0) <= 1).
  { intros p Hp. destruct (Z.eq_dec (Znth p co 0) c); lia. }
  pose proof (sum_Z_range_bounds lo hi
    (fun p => if Z.eq_dec (Znth p co 0) c then 1 else 0) 0 1 Hrange
    Hall).
  lia.
Qed.
Lemma window_remove__remove : forall co fl lo hi nation,
  0 <= lo < hi -> hi <= Zlength co -> Zlength fl = 100001 ->
  0 <= nation <= 100000 -> nation = Znth lo co 0 ->
  WindowFrequencies co fl lo hi ->
  WindowFrequencies co (replace_Znth nation (Znth nation fl 0 - 1) fl) (lo+1) hi.
Proof.
  intros co fl lo hi nation Hlo Hhi Hlen Hnation Heq Hwf c Hc.
  pose proof (Hwf c Hc) as Hsum.
  rewrite sum_Z_range_cons in Hsum by lia.
  destruct (Z.eq_dec nation c) as [Heqc|Hneq].
  - subst c. rewrite Znth_replace_Znth_Same by lia.
    destruct (Z.eq_dec (Znth lo co 0) nation); lia.
  - rewrite Znth_replace_Znth_Diff by lia.
    destruct (Z.eq_dec (Znth lo co 0) c); lia.
Qed.
Lemma country_count_remove__remove : forall co lo hi,
  0 <= lo < hi -> hi <= Zlength co ->
  CountryCount co lo hi = CountryCount co (lo+1) hi +
    (if in_dec Z.eq_dec (Znth lo co 0) (sublist (lo+1) hi co) then 0 else 1).
Proof.
  intros co lo hi Hlo Hhi. rewrite !country_count_card__remove.
  rewrite (sublist_split lo hi (lo+1) co) by lia.
  rewrite (sublist_single 0 lo co) by lia. cbn [app nodup].
  destruct (in_dec Z.eq_dec (Znth lo co 0) (sublist (lo+1) hi co)).
  - lia.
  - rewrite Zlength_cons. lia.
Qed.
Lemma removed_count_zero__remove : forall co fl lo hi nation,
  0 <= lo < hi -> hi <= Zlength co -> Zlength fl = 100001 ->
  0 <= nation <= 100000 -> nation = Znth lo co 0 ->
  WindowFrequencies co fl lo hi ->
  Znth nation (replace_Znth nation (Znth nation fl 0 - 1) fl) 0 = 0 ->
  CountryCount co lo hi - 1 = CountryCount co (lo+1) hi.
Proof.
  intros co fl lo hi nation Hlo Hhi Hlen Hnation Heq Hwf Hz.
  pose proof (window_remove__remove co fl lo hi nation Hlo Hhi Hlen Hnation Heq Hwf) as Hnew.
  apply (proj1 (frequency_membership__remove co _ (lo+1) hi nation
    ltac:(lia) Hhi Hnation Hnew)) in Hz.
  pose proof (country_count_remove__remove co lo hi Hlo Hhi) as Hcount.
  rewrite <- Heq in Hcount.
  destruct (in_dec Z.eq_dec nation (sublist (lo+1) hi co)); [contradiction|lia].
Qed.
Lemma removed_count_nonzero__remove : forall co fl lo hi nation,
  0 <= lo < hi -> hi <= Zlength co -> Zlength fl = 100001 ->
  0 <= nation <= 100000 -> nation = Znth lo co 0 ->
  WindowFrequencies co fl lo hi ->
  Znth nation (replace_Znth nation (Znth nation fl 0 - 1) fl) 0 <> 0 ->
  CountryCount co lo hi = CountryCount co (lo+1) hi.
Proof.
  intros co fl lo hi nation Hlo Hhi Hlen Hnation Heq Hwf Hnz.
  pose proof (window_remove__remove co fl lo hi nation Hlo Hhi Hlen Hnation Heq Hwf) as Hnew.
  pose proof (country_count_remove__remove co lo hi Hlo Hhi) as Hcount.
  rewrite <- Heq in Hcount.
  destruct (in_dec Z.eq_dec nation (sublist (lo+1) hi co)) as [Hin|Hnot]; [lia|].
  exfalso. apply Hnz.
  apply (proj2 (frequency_membership__remove co _ (lo+1) hi nation
    ltac:(lia) Hhi Hnation Hnew)). exact Hnot.
Qed.
Lemma sum_set_ext__window_result {A : Type} (P Q : A -> Prop)
    (FP : Finite P) (FQ : Finite Q) :
  (forall x, P x <-> Q x) ->
  @Sum.sum A P FP (fun _ => 1) = @Sum.sum A Q FQ (fun _ => 1).
Proof.
  intros Heq.
  assert (HP : Permutation (@enum A P FP) (@enum A Q FQ)).
  { apply NoDup_Permutation.
    - apply enum_nodup.
    - apply enum_nodup.
    - intro x. rewrite <- !enum_ok. apply Heq. }
  pose proof (Permutation_length HP) as Hlen.
  assert (Hones : forall (xs : list A),
    fold_right (fun _ acc => 1 + acc) 0 xs = Z.of_nat (length xs)).
  { induction xs as [|x xs IH]; [reflexivity |].
    change (1 + fold_right (fun (_ : A) acc => 1 + acc) 0 xs =
      Z.of_nat (S (length xs))).
    rewrite IH. lia. }
  unfold Sum.sum. rewrite !Hones, Hlen. reflexivity.
Qed.
Lemma sublist_member__window_result (co : list Z) lo hi c :
  0 <= lo <= hi -> hi <= Zlength co ->
  (In c (sublist lo hi co) <->
    exists p, lo <= p < hi /\ Znth p co 0 = c).
Proof.
  intros Hrange Hhi. split.
  - intro Hin. apply In_nth with (d := 0) in Hin.
    destruct Hin as (k & Hk & Hvalue).
    pose proof (Zlength_sublist lo hi co ltac:(lia)) as Hlen.
    rewrite Zlength_correct in Hlen.
    assert (Hidx : 0 <= Z.of_nat k < hi - lo) by lia.
    assert (HvalueZ : Znth (Z.of_nat k) (sublist lo hi co) 0 = c).
    { unfold Znth. rewrite Nat2Z.id. exact Hvalue. }
    rewrite Znth_sublist in HvalueZ by lia.
    exists (Z.of_nat k + lo). split; [lia | exact HvalueZ].
  - intros (p & Hp & Hvalue).
    assert (HvalueZ : Znth (p-lo) (sublist lo hi co) 0 = c).
    { rewrite Znth_sublist by lia.
      replace (p-lo+lo) with p by lia. exact Hvalue. }
    rewrite <- HvalueZ. unfold Znth. apply nth_In.
    pose proof (Zlength_sublist lo hi co ltac:(lia)) as Hlen.
    rewrite Zlength_correct in Hlen. lia.
Qed.
Lemma recent_window_equiv__window_result n total st se pt co b lo hi :
  Pre n total st se pt co -> 0 <= b < n ->
  0 <= lo <= hi -> hi <= total -> hi = Znth (b+1) se 0 ->
  (forall p, 0 <= p < lo -> Znth p pt 0 <= Znth b st 0 - 86400) ->
  (lo = hi \/ Znth b st 0 - 86400 < Znth lo pt 0) ->
  CountryCount co lo hi = RecentCountryCount pt co (Znth b st 0).
Proof.
  intros Hpre Hb Hlo Hhi Htail Hexpired Hlive.
  unfold Pre in Hpre.
  destruct Hpre as (Hn & Htotal & Hst & Hse & Hpt & Hco &
    Hstbound & Hptbound & Hcobound & Hendbound & Hinc & Hendsmono &
    Harrmono & Hfirst & Hlast & Hblock & Hprefix).
  unfold CountryCount, RecentCountryCount.
  apply sum_set_ext__window_result. intro c.
  rewrite (sublist_member__window_result co lo hi c Hlo ltac:(lia)).
  split.
  - intros (p & Hp & Hc). split.
    + rewrite <- Hc. unfold Znth. apply nth_In.
      rewrite Zlength_correct in Hco. lia.
    + exists p. split; [lia |]. split; [|exact Hc]. split.
      * destruct Hlive as [Hempty | Hlive]; [lia |].
        pose proof (Harrmono lo p ltac:(lia) ltac:(lia) ltac:(lia)). lia.
      * apply (proj1 (Hprefix b p Hb ltac:(lia))). lia.
  - intros (_ & p & Hp & Htime & Hc). exists p.
    split; [|exact Hc].
    assert (Hupper : p < Znth (b+1) se 0).
    { apply (proj2 (Hprefix b p Hb ltac:(lia))). lia. }
    split; [|lia].
    destruct (Z_lt_ge_dec p lo); [|lia].
    specialize (Hexpired p ltac:(lia)). lia.
Qed.
Lemma answers_append__window_result st pt co al b d :
  0 <= b -> Zlength al = b -> HarborAnswers st pt co al b ->
  d = RecentCountryCount pt co (Znth b st 0) ->
  HarborAnswers st pt co (al ++ [d]) (b+1).
Proof.
  intros Hb Hlen Hold Hd. unfold HarborAnswers in *.
  intros i Hi. destruct (Z_lt_ge_dec i b) as [Hib | Hib].
  - unfold Znth. rewrite app_nth1.
    + apply Hold. lia.
    + rewrite Zlength_correct in Hlen. lia.
  - assert (i=b) by lia. subst i. unfold Znth.
    rewrite app_nth2.
    + assert (Z.to_nat b - length al = 0)%nat by
        (rewrite Zlength_correct in Hlen; lia).
      rewrite H. simpl. exact Hd.
    + rewrite Zlength_correct in Hlen. lia.
Qed.
Lemma empty_window__initialization (co fl : list Z) :
  (forall j, 0 <= j <= 100000 -> Znth j fl 0 = 0) ->
  CountryCount co 0 0 = 0 /\ WindowFrequencies co fl 0 0.
Proof.
  intros Hz. split.
  - unfold CountryCount. rewrite Zsublist_nil by lia. reflexivity.
  - unfold WindowFrequencies. intros c Hc.
    rewrite Hz by exact Hc. symmetry. apply sum_Z_range_empty. lia.
Qed.
Lemma expired_prefix_mono__control n total st se pt co b h :
  Pre n total st se pt co -> 0 <= b < n -> 0 <= h ->
  (b = 0 -> h = 0) ->
  (0 < b -> forall p, 0 <= p < h ->
    Znth p pt 0 <= Znth (b - 1) st 0 - 86400) ->
  forall p, 0 <= p < h -> Znth p pt 0 <= Znth b st 0 - 86400.
Proof.
  intros HP Hb Hh Hz Hold p Hp.
  destruct (Z.eq_dec b 0) as [Heq|Hne].
  - specialize (Hz Heq). lia.
  - assert (Hmono : mono_inc st) by (unfold Pre in HP; tauto).
    assert (Hlen : Zlength st = n) by (unfold Pre in HP; tauto).
    specialize (Hold ltac:(lia) p Hp).
    unfold mono_inc in Hmono.
    pose proof (Hmono (b - 1) b ltac:(lia) ltac:(lia) ltac:(lia)).
    lia.
Qed.
Lemma ends_bound__control n total st se pt co i :
  Pre n total st se pt co -> 0 <= i < n + 1 ->
  0 <= Znth i se 0 <= total.
Proof.
  intros HP Hi.
  assert (HF : Forall (fun e => 0 <= e <= total) se)
    by (unfold Pre in HP; tauto).
  assert (Hlen : Zlength se = n + 1) by (unfold Pre in HP; tauto).
  apply (proj1 (Forall_Znth (fun e => 0 <= e <= total) 0 se) HF).
  lia.
Qed.
Lemma ends_adjacent__control n total st se pt co b :
  Pre n total st se pt co -> 0 <= b < n ->
  Znth b se 0 <= Znth (b + 1) se 0.
Proof.
  intros HP Hb.
  assert (HM : mono_nondec se) by (unfold Pre in HP; tauto).
  assert (Hlen : Zlength se = n + 1) by (unfold Pre in HP; tauto).
  unfold mono_nondec in HM.
  apply HM; lia.
Qed.
