From Stdlib Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From MaxMinLib Require Import MaxMin Interface.

Local Open Scope Z_scope.

Definition ContainsDecimalSeven (number : Z) : Prop :=
  exists position, 0 <= position /\ (number / 10 ^ position) mod 10 = 7.

Definition ForbiddenByEarlierDivisor (number bound : Z) : Prop :=
  exists divisor quotient,
    1 <= divisor < bound /\ 0 < quotient /\
    number = divisor * quotient /\ ContainsDecimalSeven divisor.

Definition ForbiddenNumber (number : Z) : Prop :=
  exists divisor quotient,
    0 < divisor /\ 0 < quotient /\
    number = divisor * quotient /\ ContainsDecimalSeven divisor.

Definition NextReportableNumber (number answer : Z) : Prop :=
  min_value_of_subset Z.le
    (fun candidate : Z => number < candidate /\ ~ ForbiddenNumber candidate)
    (fun candidate => candidate) answer.

Definition NumberGameAnswer (number answer : Z) : Prop :=
  (ForbiddenNumber number /\ answer = -1) \/
  (~ ForbiddenNumber number /\ NextReportableNumber number answer).

Definition RemainingDigitsContainSeven (original remaining : Z) : Prop :=
  ContainsDecimalSeven original <-> ContainsDecimalSeven remaining.

Definition SieveAfterEarlierDivisors (flags : list Z) (seed : Z) : Prop :=
  forall number, 1 <= number <= 10000000 ->
    (Znth number flags 0 = 1 /\ ForbiddenByEarlierDivisor number seed) \/
    (Znth number flags 0 = 0 /\ ~ ForbiddenByEarlierDivisor number seed).

Definition SieveDuringMultiples (flags : list Z) (seed multiple : Z) : Prop :=
  forall number, 1 <= number <= 10000000 ->
    let processed :=
      ForbiddenByEarlierDivisor number seed \/
      (number < multiple /\ exists quotient, 0 < quotient /\ number = seed * quotient) in
    (Znth number flags 0 = 1 /\ processed) \/
    (Znth number flags 0 = 0 /\ ~ processed).

Definition CompletedAnswerSuffix (answers : list Z) (number : Z) : Prop :=
  forall completed, number < completed <= 10000000 ->
    NumberGameAnswer completed (Znth completed answers 0).

(* Examine the smaller factor of every possible factorization of the sentinel. *)
Definition SentinelSmallDivisorCheck (candidate_nat : nat) : bool :=
  let candidate := Z.of_nat candidate_nat in
  negb (10000001 mod candidate =? 0) ||
  ((candidate =? 1) || (candidate =? 11)).

Lemma sentinel_small_divisors :
  forall divisor, 1 <= divisor <= 3162 -> 10000001 mod divisor = 0 ->
    divisor = 1 \/ divisor = 11.
Proof.
  assert (Hchecked : forallb SentinelSmallDivisorCheck (seq 1 3162) = true)
    by (vm_compute; reflexivity).
  intros divisor Hbound Hdivides.
  apply forallb_forall with (x := Z.to_nat divisor) in Hchecked.
  - unfold SentinelSmallDivisorCheck in Hchecked.
    rewrite Z2Nat.id in Hchecked by lia.
    rewrite Hdivides in Hchecked.
    change (((divisor =? 1) || (divisor =? 11))%bool = true) in Hchecked.
    apply Bool.orb_true_iff in Hchecked.
    destruct Hchecked as [Hone | Heleven]; [left | right]; now apply Z.eqb_eq.
  - apply in_seq.
    lia.
Qed.

Lemma sentinel_factor_has_no_seven :
  forall factor, factor = 1 \/ factor = 11 \/ factor = 909091 \/ factor = 10000001 ->
    ~ ContainsDecimalSeven factor.
Proof.
  intros factor Hfactor [position [Hposition Hseven]].
  assert (Hbound : 0 < factor < 100000000) by lia.
  assert (Hsmall_position : position < 8).
  { destruct (Z_lt_ge_dec position 8) as [Hsmall | Hlarge]; [exact Hsmall |].
    assert (Hpower : 10 ^ 8 <= 10 ^ position) by (apply Z.pow_le_mono_r; lia).
    change (100000000 <= 10 ^ position) in Hpower.
    rewrite Z.div_small in Hseven by lia.
    discriminate. }
  assert (Hcases : position = 0 \/ position = 1 \/ position = 2 \/
    position = 3 \/ position = 4 \/ position = 5 \/ position = 6 \/ position = 7) by lia.
  destruct Hfactor as [-> | [-> | [-> | ->]]];
    destruct Hcases as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]];
    discriminate.
Qed.

Lemma number_game_upper_sentinel_is_reportable : ~ ForbiddenNumber 10000001.
Proof.
  intros (divisor & quotient & Hdivisor & Hquotient & Hproduct & Hseven).
  assert (Hsmall : divisor <= 3162 \/ quotient <= 3162) by nia.
  destruct Hsmall as [Hd | Hq].
  - assert (Hmod : 10000001 mod divisor = 0).
    { rewrite Hproduct, Z.mul_comm. apply Z.mod_mul. lia. }
    pose proof (sentinel_small_divisors divisor ltac:(lia) Hmod) as Hfactor.
    apply (sentinel_factor_has_no_seven divisor); [tauto | exact Hseven].
  - assert (Hmod : 10000001 mod quotient = 0).
    { rewrite Hproduct. apply Z.mod_mul. lia. }
    pose proof (sentinel_small_divisors quotient ltac:(lia) Hmod) as Hsmall_factor.
    assert (Hfactor : divisor = 909091 \/ divisor = 10000001).
    { destruct Hsmall_factor as [-> | ->]; nia. }
    apply (sentinel_factor_has_no_seven divisor); [tauto | exact Hseven].
Qed.


Lemma multiples_frontier__sieve_transition :
  forall seed multiple number,
    1 <= seed -> seed <= multiple -> Z.rem multiple seed = 0 ->
    ((number < multiple + seed /\ exists quotient, 0 < quotient /\ number = seed * quotient) <->
     ((number < multiple /\ exists quotient, 0 < quotient /\ number = seed * quotient) \/
      number = multiple)).
Proof.
  intros seed multiple number Hseed Hseed_le_multiple Hmultiple_mod.
  assert (Hseed_nonzero : seed <> 0) by lia.
  apply (proj1 (Z.rem_divide multiple seed Hseed_nonzero)) in Hmultiple_mod.
  destruct Hmultiple_mod as [multiple_quotient Hmultiple_product].
  rewrite Z.mul_comm in Hmultiple_product.
  split.
  - intros [Hlt [quotient [Hquotient Hnumber]]].
    destruct (Z_lt_ge_dec number multiple) as [Hless | Hge].
    + left. split; [exact Hless |]. exists quotient. split; assumption.
    + right.
      assert (Hprod_ge : seed * multiple_quotient <= seed * quotient) by lia.
      assert (Hquotient_ge : multiple_quotient <= quotient) by nia.
      assert (Hprod_lt : seed * quotient < seed * (multiple_quotient + 1)) by lia.
      assert (Hquotient_lt : quotient < multiple_quotient + 1) by nia.
      assert (Hquotient_eq : quotient = multiple_quotient) by lia.
      subst quotient. lia.
  - intros [[Hlt [quotient [Hquotient Hnumber]]] | Heq].
    + split; [lia |]. exists quotient. split; assumption.
    + split; [lia |].
      subst number.
      assert (Hquotient : 0 < multiple_quotient) by lia.
      exists multiple_quotient. split; [exact Hquotient |].
      exact Hmultiple_product.
Qed.
Lemma earlier_divisor_transitive__sieve_transition :
  forall seed divisor quotient,
    1 <= divisor < seed -> 0 < quotient -> seed = divisor * quotient ->
    ContainsDecimalSeven divisor ->
    forall new_quotient, 0 < new_quotient ->
      ForbiddenByEarlierDivisor (seed * new_quotient) seed.
Proof.
  intros seed divisor quotient Hdivisor Hquotient Hseed Hseven new_quotient Hnew.
  unfold ForbiddenByEarlierDivisor.
  exists divisor, (quotient * new_quotient).
  split; [exact Hdivisor |].
  split; [nia |].
  split; [subst seed; nia |].
  exact Hseven.
Qed.
Lemma decimal_drop_nonseven__decimal_digits :
  forall value, 0 <= value -> value mod 10 <> 7 ->
    ContainsDecimalSeven value <-> ContainsDecimalSeven (value / 10).
Proof.
  intros value Hnonneg Hlast.
  split.
  - intros [position [Hposition Hdigit]].
    assert (Hposition_case : position = 0 \/ 1 <= position) by lia.
    destruct Hposition_case as [Hzero | Hpositive].
    + subst position.
      simpl in Hdigit.
      rewrite Z.div_1_r in Hdigit.
      contradiction.
    + exists (position - 1).
      split; [lia |].
      assert (Hpower : 10 ^ position = 10 * 10 ^ (position - 1)).
      { assert (Hsucc : position = Z.succ (position - 1)) by lia.
        rewrite Hsucc at 1.
        rewrite Z.pow_succ_r by lia.
        ring. }
      rewrite Hpower in Hdigit.
      rewrite <- Z.div_div in Hdigit by lia.
      exact Hdigit.
  - intros [position [Hposition Hdigit]].
    exists (position + 1).
    split; [lia |].
    assert (Hpower : 10 ^ (position + 1) = 10 * 10 ^ position).
    { assert (Hsucc : position + 1 = Z.succ position) by lia.
      rewrite Hsucc at 1.
      rewrite Z.pow_succ_r by lia.
      ring. }
    rewrite Hpower.
    rewrite <- Z.div_div by lia.
    exact Hdigit.
Qed.
Lemma decimal_zero_no_seven__decimal_digits : ~ ContainsDecimalSeven 0.
Proof.
  intros [position [Hposition Hdigit]].
  assert (Hpower : 0 < 10 ^ position) by (apply Z.pow_pos_nonneg; lia).
  rewrite Z.div_0_l in Hdigit by lia.
  simpl in Hdigit.
  discriminate.
Qed.
Lemma decimal_last_digit_seven__decimal_digits :
  forall value, value mod 10 = 7 -> ContainsDecimalSeven value.
Proof.
  intros value Hdigit.
  exists 0.
  split; [lia |].
  simpl.
  rewrite Z.div_1_r.
  exact Hdigit.
Qed.
Lemma completed_sieve_equivalence__answer_suffix :
  forall number, 1 <= number <= 10000000 ->
    ForbiddenByEarlierDivisor number 10000001 <-> ForbiddenNumber number.
Proof.
  intros number Hbounds; split.
  - intros (divisor & quotient & Hdivisor & Hquotient & Hproduct & Hseven).
    exists divisor, quotient. split; [lia |].
    split; [exact Hquotient |].
    split; [exact Hproduct | exact Hseven].
  - intros (divisor & quotient & Hdivisor & Hquotient & Hproduct & Hseven).
    exists divisor, quotient.
    assert (Hdivisor_le_number : divisor <= number) by nia.
    split; [split; [lia | lia] |].
    split; [exact Hquotient |].
    split; [exact Hproduct | exact Hseven].
Qed.
Lemma final_sieve_forbidden__answer_suffix :
  forall flags number, SieveAfterEarlierDivisors flags 10000001 ->
    1 <= number <= 10000000 -> Znth number flags 0 <> 0 -> ForbiddenNumber number.
Proof.
  intros flags number Hsieve Hbounds Hflag.
  pose proof (Hsieve number Hbounds) as Hcases.
  destruct Hcases as [[_ Hforbidden] | [Hzero Hnot]].
  - apply (completed_sieve_equivalence__answer_suffix number Hbounds); assumption.
  - contradiction.
Qed.
Lemma final_sieve_reportable__answer_suffix :
  forall flags number, SieveAfterEarlierDivisors flags 10000001 ->
    1 <= number <= 10000000 -> Znth number flags 0 = 0 -> ~ ForbiddenNumber number.
Proof.
  intros flags number Hsieve Hbounds Hflag Hforbidden.
  apply (completed_sieve_equivalence__answer_suffix number Hbounds) in Hforbidden.
  pose proof (Hsieve number Hbounds) as Hcases.
  destruct Hcases as [[Hone _] | [_ Hnot]]; [lia | exact (Hnot Hforbidden)].
Qed.
Lemma next_minimum_predecessor__answer_suffix :
  forall number next, 1 <= number -> NextReportableNumber number next ->
    ForbiddenNumber number -> NextReportableNumber (number - 1) next.
Proof.
  intros number next Hpositive Hnext Hforbidden.
  unfold NextReportableNumber in *.
  destruct Hnext as [witness [Hobject Hvalue]].
  destruct Hobject as [[Hgreater Hnot] Hleast].
  exists witness.
  split.
  - split.
    + split; [lia | exact Hnot].
    + intros candidate Hcandidate.
      destruct Hcandidate as [HcandidateGreater HcandidateNot].
      apply Hleast.
      split; [| exact HcandidateNot].
      destruct (Z.eq_dec candidate number); [subst; contradiction | lia].
  - exact Hvalue.
Qed.
Lemma next_reportable_self_predecessor__answer_suffix :
  forall number, 1 <= number -> ~ ForbiddenNumber number -> NextReportableNumber (number - 1) number.
Proof.
  intros number Hpositive Hreportable.
  unfold NextReportableNumber.
  exists number.
  split.
  - split.
    + split; [lia | exact Hreportable].
    + intros candidate Hcandidate.
      destruct Hcandidate as [Hgt _].
      lia.
  - reflexivity.
Qed.
Lemma decimal_seven_78125__answer_suffix : ContainsDecimalSeven 78125.
Proof.
  exists 4. split; [lia | vm_compute; reflexivity].
Qed.
Lemma forbidden_10000000__answer_suffix : ForbiddenNumber 10000000.
Proof.
  exists 78125, 128.
  split; [lia |].
  split; [lia |].
  split; [vm_compute; reflexivity |].
  exact decimal_seven_78125__answer_suffix.
Qed.
Lemma number_game_answer_nonzero__answer_suffix :
  forall number answer, 1 <= number -> NumberGameAnswer number answer -> answer <> 0.
Proof.
  intros number answer Hpositive Hanswer.
  destruct Hanswer as [[_ Hminus] | [_ Hmin]].
  - lia.
  - unfold NextReportableNumber in Hmin.
    destruct Hmin as [candidate [Hobj Heq]].
    destruct Hobj as [Hmembership Hleast].
    unfold SetElement.SetsEle.In in Hmembership.
    destruct Hmembership as [Hgreater _].
    subst answer.
    lia.
Qed.
Lemma out_of_range_answer_implies_length__answer_suffix :
  forall answers number, 1 <= number <= 10000000 -> CompletedAnswerSuffix answers number ->
    number < 10000000 -> 10000000 < Zlength answers.
Proof.
  intros answers number Hbounds Hsuffix Hlt.
  assert (Hrange : number < 10000000 <= 10000000) by lia.
  pose proof (Hsuffix 10000000 Hrange) as Hanswer.
  assert (Hnonzero : Znth 10000000 answers 0 <> 0)
    by (exact (number_game_answer_nonzero__answer_suffix 10000000
          (Znth 10000000 answers 0) ltac:(lia) Hanswer)).
  destruct (Z_lt_ge_dec 10000000 (Zlength answers)) as [Hlen | Hout].
  - exact Hlen.
  - assert (Hzero : Znth 10000000 answers 0 = 0).
    { unfold Znth.
      rewrite nth_overflow; [reflexivity |].
      rewrite Zlength_correct in Hout.
      lia. }
    contradiction.
Qed.
