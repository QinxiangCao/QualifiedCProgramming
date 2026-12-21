From Stdlib Require Import ZArith List.
From SumLib Require Import Sum ZRange.
Local Open Scope Z_scope.

(** Gregorian calendar semantics, using divisibility rather than a program's
    remainder tests to state the leap-year condition. *)
Definition GregorianLeapYear (year : Z) : Prop :=
  ((4 | year) /\ ~ (100 | year)) \/ (400 | year).

Definition MonthDays (year month : Z) : Z :=
  if prop_dec (month = 2) then
    if prop_dec (GregorianLeapYear year) then 29 else 28
  else if prop_dec (month = 4 \/ month = 6 \/ month = 9 \/ month = 11)
       then 30 else 31.

Definition MonthDayValid (year month day : Z) : Prop :=
  1 <= month <= 12 /\ 1 <= day <= MonthDays year month.

Definition GregorianDate (date : Z) : Prop :=
  1000 <= date / 10000 <= 9999 /\
  MonthDayValid (date / 10000) ((date / 100) mod 100) (date mod 100).

(** Opposite decimal digit positions, exactly as in the problem statement. *)
Definition EightDigitPalindrome (date : Z) : Prop :=
  date mod 10 = date / 10000000 /\
  (date / 10) mod 10 = (date / 1000000) mod 10 /\
  (date / 100) mod 10 = (date / 100000) mod 10 /\
  (date / 1000) mod 10 = (date / 10000) mod 10.

(** Decimal reversal is specified by its four digits, not by the C expression. *)
Definition FourDigitReverse (year reversed : Z) : Prop :=
  exists a b c d : Z,
    0 <= a <= 9 /\ 0 <= b <= 9 /\
    0 <= c <= 9 /\ 0 <= d <= 9 /\
    year = 1000 * a + 100 * b + 10 * c + d /\
    reversed = 1000 * d + 100 * c + 10 * b + a.

(** Cardinality of the actual date set below a year boundary. In particular,
    boundary 10000 includes every date allowed by the problem. *)
Definition PalindromicDateCount (first last before_year : Z) : Z :=
  sum (fun date : Z =>
         10000000 <= date < 100000000 /\
         GregorianDate date /\ EightDigitPalindrome date /\
         first <= date <= last /\ date / 10000 < before_year)
      (fun _ => 1).

Definition Pre (first last : Z) : Prop :=
  10000101 <= first <= last /\ last <= 99991231 /\
  GregorianDate first /\ GregorianDate last.

Definition Spec (first last result : Z) : Prop :=
  result = PalindromicDateCount first last 10000.

From Stdlib Require Import Lia Sorting.Permutation.
From Stdlib Require Import Psatz.
From Stdlib Require Import Lia.
Lemma decimal_four_digits__year_transition : forall y a b c d,
  0 <= a <= 9 -> 0 <= b <= 9 -> 0 <= c <= 9 -> 0 <= d <= 9 ->
  y = 1000*a + 100*b + 10*c + d ->
  y / 1000 = a /\ (y / 100) mod 10 = b /\
  (y / 10) mod 10 = c /\ y mod 10 = d.
Proof.
  intros y a b c d Ha Hb Hc Hd Hy.
  assert (H1000 : y / 1000 = a).
  { symmetry. apply Z.div_unique_pos with (r := 100*b+10*c+d); lia. }
  assert (H100 : y / 100 = 10*a+b).
  { symmetry. apply Z.div_unique_pos with (r := 10*c+d); lia. }
  assert (H10 : y / 10 = 100*a+10*b+c).
  { symmetry. apply Z.div_unique_pos with (r := d); lia. }
  rewrite H1000, H100, H10. repeat split; try reflexivity.
  - symmetry. apply Z.mod_unique_pos with (q := a); lia.
  - symmetry. apply Z.mod_unique_pos with (q := 10*a+b); lia.
  - symmetry. apply Z.mod_unique_pos with (q := 100*a+10*b+c); lia.
Qed.
Lemma decimal_low_block__year_transition : forall y r,
  0 <= r < 10000 ->
  (10000*y+r)/10000 = y /\
  ((10000*y+r)/100) mod 100 = r/100 /\
  (10000*y+r) mod 100 = r mod 100.
Proof.
  intros y r Hr.
  pose proof (Z.div_mod r 100 ltac:(lia)) as Heq.
  pose proof (Z.mod_pos_bound r 100 ltac:(lia)) as Hmod.
  assert (Hq : 0 <= r/100 < 100) by lia.
  assert (H10000 : (10000*y+r)/10000 = y).
  { symmetry. apply Z.div_unique_pos with (r := r); lia. }
  assert (H100 : (10000*y+r)/100 = 100*y+r/100).
  { symmetry. apply Z.div_unique_pos with (r := r mod 100); lia. }
  rewrite H10000, H100. split; [reflexivity|]. split.
  - symmetry. apply Z.mod_unique_pos with (q := y); lia.
  - symmetry. apply Z.mod_unique_pos with (q := 100*y+r/100); lia.
Qed.
Lemma decimal_candidate_characterization__year_transition : forall y r,
  1000 <= y <= 9999 -> 0 <= r <= 9999 -> FourDigitReverse y r ->
  10000000 <= 10000*y+r < 100000000 /\
  (10000*y+r)/10000 = y /\
  EightDigitPalindrome (10000*y+r) /\
  (GregorianDate (10000*y+r) <-> MonthDayValid y (r/100) (r mod 100)) /\
  (forall z, EightDigitPalindrome z -> z/10000 = y -> z = 10000*y+r).
Proof.
  intros y r Hy Hr (a & b & c & d & Ha & Hb & Hc & Hd & Hyr & Hrr).
  pose proof (decimal_four_digits__year_transition y a b c d Ha Hb Hc Hd Hyr)
    as (Hy1000 & Hy100 & Hy10 & Hy0).
  pose proof (decimal_low_block__year_transition y r ltac:(lia))
    as (Hyear & Hmonth & Hday).
  assert (Hhigh5 : (10000*y+r)/100000 = y/10).
  { change ((10000*y+r)/(10000*10) = y/10).
    rewrite <- (Z.div_div (10000*y+r) 10000 10) by lia. now rewrite Hyear. }
  assert (Hhigh6 : (10000*y+r)/1000000 = y/100).
  { change ((10000*y+r)/(10000*100) = y/100).
    rewrite <- (Z.div_div (10000*y+r) 10000 100) by lia. now rewrite Hyear. }
  assert (Hhigh7 : (10000*y+r)/10000000 = y/1000).
  { change ((10000*y+r)/(10000*1000) = y/1000).
    rewrite <- (Z.div_div (10000*y+r) 10000 1000) by lia. now rewrite Hyear. }
  assert (Hlow3 : (10000*y+r)/1000 = 10*y+d).
  { symmetry. apply Z.div_unique_pos with (r := 100*c+10*b+a); lia. }
  assert (Hlow2 : (10000*y+r)/100 = 100*y+10*d+c).
  { symmetry. apply Z.div_unique_pos with (r := 10*b+a); lia. }
  assert (Hlow1 : (10000*y+r)/10 = 1000*y+100*d+10*c+b).
  { symmetry. apply Z.div_unique_pos with (r := a); lia. }
  assert (Hlow0 : (10000*y+r) mod 10 = a).
  { symmetry. apply Z.mod_unique_pos with (q := 1000*y+100*d+10*c+b); lia. }
  assert (Hp : EightDigitPalindrome (10000*y+r)).
  { unfold EightDigitPalindrome.
    rewrite Hlow0, Hlow1, Hlow2, Hlow3, Hhigh5, Hhigh6, Hhigh7, Hyear.
    rewrite Hy1000, Hy100, Hy10, Hy0. repeat split; try reflexivity.
    - symmetry. apply Z.mod_unique_pos with (q := 100*y+10*d+c); lia.
    - symmetry. apply Z.mod_unique_pos with (q := 10*y+d); lia.
    - symmetry. apply Z.mod_unique_pos with (q := y); lia. }
  split; [lia|]. split; [exact Hyear|]. split; [exact Hp|]. split.
  - unfold GregorianDate. rewrite Hyear, Hmonth, Hday. tauto.
  - intros z (Hz0 & Hz1 & Hz2 & Hz3) Hzy.
    assert (Hz5 : z/100000 = y/10).
    { change (z/(10000*10) = y/10).
      rewrite <- (Z.div_div z 10000 10) by lia. now rewrite Hzy. }
    assert (Hz6 : z/1000000 = y/100).
    { change (z/(10000*100) = y/100).
      rewrite <- (Z.div_div z 10000 100) by lia. now rewrite Hzy. }
    assert (Hz7 : z/10000000 = y/1000).
    { change (z/(10000*1000) = y/1000).
      rewrite <- (Z.div_div z 10000 1000) by lia. now rewrite Hzy. }
    rewrite Hz7, Hy1000 in Hz0.
    rewrite Hz6, Hy100 in Hz1.
    rewrite Hz5, Hy10 in Hz2.
    rewrite Hzy, Hy0 in Hz3.
    pose proof (Z.div_mod z 10 ltac:(lia)) as H0.
    pose proof (Z.div_mod (z/10) 10 ltac:(lia)) as H1.
    pose proof (Z.div_mod (z/100) 10 ltac:(lia)) as H2.
    pose proof (Z.div_mod (z/1000) 10 ltac:(lia)) as H3.
    rewrite (Z.div_div z 10 10) in H1 by lia.
    rewrite (Z.div_div z 100 10) in H2 by lia.
    rewrite (Z.div_div z 1000 10) in H3 by lia.
    change (z/10 = 10*(z/100) + (z/10) mod 10) in H1.
    change (z/100 = 10*(z/1000) + (z/100) mod 10) in H2.
    change (z/1000 = 10*(z/10000) + (z/1000) mod 10) in H3.
    rewrite Hzy in H3. lia.
Qed.
Lemma cardinality_enum_length__year_transition : forall (P : Z -> Prop) (FP : Finite P),
  @sum Z P FP (fun _ => 1) = Z.of_nat (length (@enum Z P FP)).
Proof.
  intros P FP. unfold sum.
  generalize (@enum Z P FP). intros xs. induction xs as [|a xs IH].
  - reflexivity.
  - change (1 + fold_right (fun _ acc : Z => 1+acc) 0 xs =
      Z.of_nat (S (length xs))).
    rewrite Nat2Z.inj_succ, IH. lia.
Qed.
Lemma finite_cardinality_ext__year_transition : forall (P Q : Z -> Prop)
  (FP : Finite P) (FQ : Finite Q),
  (forall x, P x <-> Q x) ->
  @sum Z P FP (fun _ => 1) = @sum Z Q FQ (fun _ => 1).
Proof.
  intros P Q FP FQ Heq. rewrite !cardinality_enum_length__year_transition.
  f_equal. apply Permutation_length, NoDup_Permutation;
    try apply enum_nodup.
  intro x. rewrite <- !enum_ok. apply Heq.
Qed.
Lemma finite_cardinality_insert__year_transition : forall (P Q : Z -> Prop)
  (FP : Finite P) (FQ : Finite Q) z,
  ~ P z -> (forall x, Q x <-> P x \/ x=z) ->
  @sum Z Q FQ (fun _ => 1) = @sum Z P FP (fun _ => 1) + 1.
Proof.
  intros P Q FP FQ z Hfresh Heq.
  rewrite !cardinality_enum_length__year_transition.
  assert (Hperm : Permutation (@enum Z Q FQ) (z :: @enum Z P FP)).
  { apply NoDup_Permutation.
    - apply enum_nodup.
    - constructor.
      + intro H. apply Hfresh. now apply enum_ok.
      + apply enum_nodup.
    - intro x. rewrite <- (enum_ok x). simpl.
      rewrite <- (enum_ok x), Heq. split.
      + intros [Hp|He]; [right; exact Hp|left; symmetry; exact He].
      + intros [He|Hp]; [right; symmetry; exact He|left; exact Hp]. }
  apply Permutation_length in Hperm. simpl in Hperm. lia.
Qed.
Lemma paldate_count_step__year_transition : forall first last y r,
  1000 <= y <= 9999 -> 0 <= r <= 9999 -> FourDigitReverse y r ->
  PalindromicDateCount first last (y+1) =
    PalindromicDateCount first last y +
    (if prop_dec (first <= 10000*y+r <= last /\
                  MonthDayValid y (r/100) (r mod 100)) then 1 else 0).
Proof.
  intros first last y r Hy Hr Hrev.
  pose proof (decimal_candidate_characterization__year_transition y r Hy Hr Hrev)
    as (Hrange & Hyear & Hpal & Hvalid & Hunique).
  unfold PalindromicDateCount.
  destruct (prop_dec (first <= 10000*y+r <= last /\
                     MonthDayValid y (r/100) (r mod 100))) as [Hin|Hout].
  - apply finite_cardinality_insert__year_transition with (z := 10000*y+r).
    + intros (_ & _ & _ & _ & Hlt). rewrite Hyear in Hlt. lia.
    + intro x. split.
      * intros (Hxrange & Hxvalid & Hxpal & Hxinterval & Hxyear).
        destruct (Z_lt_ge_dec (x/10000) y) as [Hlt|Hge].
        -- left. exact (conj Hxrange (conj Hxvalid (conj Hxpal (conj Hxinterval Hlt)))).
        -- right. apply Hunique; [exact Hxpal|lia].
      * intros [Hx | Hxeq].
        -- destruct Hx as (Hxr & Hxv & Hxp & Hxi & Hxy).
           split; [exact Hxr|]. split; [exact Hxv|]. split; [exact Hxp|].
           split; [exact Hxi|]. lia.
        -- subst x. destruct Hin as [Hi Hv]. split; [exact Hrange|].
           split; [now apply Hvalid|]. split; [exact Hpal|].
           split; [exact Hi|]. rewrite Hyear. lia.
  - rewrite Z.add_0_r. symmetry. apply finite_cardinality_ext__year_transition.
    intro x. split.
    + intros (Hxr & Hxv & Hxp & Hxi & Hxy).
      split; [exact Hxr|]. split; [exact Hxv|]. split; [exact Hxp|].
      split; [exact Hxi|]. lia.
    + intros (Hxr & Hxv & Hxp & Hxi & Hxy).
      assert (Hlt : x/10000 < y).
      { destruct (Z_lt_ge_dec (x/10000) y) as [Hlt|Hge]; [exact Hlt|].
        assert (Hx : x = 10000*y+r) by (apply Hunique; [exact Hxp|lia]).
        subst x. exfalso. apply Hout. split; [exact Hxi|now apply Hvalid]. }
      exact (conj Hxr (conj Hxv (conj Hxp (conj Hxi Hlt)))).
Qed.
Lemma reverse_digits__reverse_spec (year : Z) :
  1000 <= year <= 9999 ->
  let reversed := Z.rem year 10 * 1000 +
                  Z.rem (Z.quot year 10) 10 * 100 +
                  Z.rem (Z.quot year 100) 10 * 10 + Z.quot year 1000 in
  FourDigitReverse year reversed /\ 0 <= reversed <= 9999.
Proof.
  intros Hy; cbn zeta.
  assert (Hq10 : 0 <= Z.quot year 10) by (apply Z.quot_pos; lia).
  assert (Hq100 : 0 <= Z.quot year 100) by (apply Z.quot_pos; lia).
  assert (Hq1000 : 0 <= Z.quot year 1000) by (apply Z.quot_pos; lia).
  pose proof (Z.rem_bound_pos year 10 ltac:(lia) ltac:(lia)) as Hd.
  pose proof (Z.rem_bound_pos (Z.quot year 10) 10 Hq10 ltac:(lia)) as Hc.
  pose proof (Z.rem_bound_pos (Z.quot year 100) 10 Hq100 ltac:(lia)) as Hb.
  pose proof (Z.rem_bound_pos year 1000 ltac:(lia) ltac:(lia)) as Hrem1000.
  pose proof (Z.quot_rem' year 10) as Hdec1.
  pose proof (Z.quot_rem' (Z.quot year 10) 10) as Hdec2.
  pose proof (Z.quot_rem' (Z.quot year 100) 10) as Hdec3.
  pose proof (Z.quot_rem' year 1000) as Hdec1000.
  assert (Hqq100 : Z.quot (Z.quot year 10) 10 = Z.quot year 100).
  { rewrite Z.quot_quot by lia. reflexivity. }
  assert (Hqq1000 : Z.quot (Z.quot year 100) 10 = Z.quot year 1000).
  { rewrite Z.quot_quot by lia. reflexivity. }
  rewrite Hqq100 in Hdec2.
  rewrite Hqq1000 in Hdec3.
  split.
  - unfold FourDigitReverse.
    exists (Z.quot year 1000), (Z.rem (Z.quot year 100) 10),
           (Z.rem (Z.quot year 10) 10), (Z.rem year 10).
    repeat split; lia.
  - lia.
Qed.
Lemma year_digit_bounds__reverse_safety (year : Z) :
  1000 <= year <= 9999 ->
  0 <= Z.rem year 10 < 10 /\
  0 <= Z.rem (Z.quot year 10) 10 < 10 /\
  0 <= Z.rem (Z.quot year 100) 10 < 10 /\
  0 <= Z.quot year 1000 <= 9.
Proof.
  intros [Hlo Hhi].
  pose proof (Z.rem_bound_pos year 10 ltac:(lia) ltac:(lia)) as Hd.
  pose proof (Z.quot_pos year 10 ltac:(lia) ltac:(lia)) as Hq10.
  pose proof (Z.quot_pos year 100 ltac:(lia) ltac:(lia)) as Hq100.
  pose proof (Z.quot_pos year 1000 ltac:(lia) ltac:(lia)) as Hq1000.
  pose proof (Z.rem_bound_pos (Z.quot year 10) 10 Hq10 ltac:(lia)) as Hc.
  pose proof (Z.rem_bound_pos (Z.quot year 100) 10 Hq100 ltac:(lia)) as Hb.
  pose proof (Z.quot_le_mono year 9999 1000 ltac:(lia) Hhi) as Ha.
  change (Z.quot year 1000 <= 9) in Ha.
  lia.
Qed.
Lemma leap_remainders__leap_calendar (year : Z) :
  GregorianLeapYear year <->
  ((Z.rem year 4 = 0 /\ Z.rem year 100 <> 0) \/ Z.rem year 400 = 0).
Proof.
  unfold GregorianLeapYear.
  rewrite (Z.rem_divide year 4 ltac:(lia)),
          (Z.rem_divide year 100 ltac:(lia)),
          (Z.rem_divide year 400 ltac:(lia)).
  tauto.
Qed.
Lemma initial_count_zero__count_boundaries : forall first last,
  PalindromicDateCount first last 1000 = 0.
Proof.
  intros first last.
  unfold PalindromicDateCount.
  rewrite (sum_ext _ (fun _ : Z => 1) (fun _ : Z => 0)).
  - apply sum_zero.
  - intros date (_ & [Hyear Hcalendar] & Hpalindrome & Hinterval & Hcut).
    lia.
Qed.
