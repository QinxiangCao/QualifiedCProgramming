From Stdlib Require Import ZArith Lia.
From SumLib Require Import Sum ZRange.
Local Open Scope Z_scope.

(** There are at most six decimal positions in any permitted input.  A
    position contributes exactly when its base-ten digit is 2; leading zeroes
    contribute zero.  This definition does not prescribe an algorithm. *)
Definition DecimalTwos (n : Z) : Z :=
  Sum.sum (fun k => 0 <= k < 6)
    (fun k => if Z.eqb ((n / 10 ^ k) mod 10) 2 then 1 else 0).

(** The number of digit-2 occurrences in the inclusive integer interval. *)
Definition DigitStatistics (left right answer : Z) : Prop :=
  answer = Sum.sum (fun n => left <= n < right + 1) DecimalTwos.

Lemma decimal_twos_expanded__decimal_transitions : forall n,
  DecimalTwos n =
    (if Z.eqb (n mod 10) 2 then 1 else 0) +
    (if Z.eqb ((n / 10) mod 10) 2 then 1 else 0) +
    (if Z.eqb ((n / 100) mod 10) 2 then 1 else 0) +
    (if Z.eqb ((n / 1000) mod 10) 2 then 1 else 0) +
    (if Z.eqb ((n / 10000) mod 10) 2 then 1 else 0) +
    (if Z.eqb ((n / 100000) mod 10) 2 then 1 else 0).
Proof.
  intros n. unfold DecimalTwos. rewrite sum_range_unfold.
  unfold Zrange. simpl.
  rewrite Z.div_1_r.
  change (Z.pow_pos 10 1) with 10.
  change (Z.pow_pos 10 2) with 100.
  change (Z.pow_pos 10 3) with 1000.
  change (Z.pow_pos 10 4) with 10000.
  change (Z.pow_pos 10 5) with 100000.
  ring.
Qed.

Lemma decimal_twos_bounds__decimal_transitions : forall n,
  0 <= DecimalTwos n <= 6.
Proof.
  intros n. rewrite decimal_twos_expanded__decimal_transitions.
  repeat match goal with
  | |- context [if ?b then _ else _] => destruct b
  end; lia.
Qed.

Lemma decimal_twos_step__decimal_transitions : forall n,
  0 <= n <= 100000 ->
  DecimalTwos n =
    (if Z.eqb (n mod 10) 2 then 1 else 0) + DecimalTwos (n / 10).
Proof.
  intros n Hn.
  rewrite !decimal_twos_expanded__decimal_transitions.
  rewrite !Z.div_div by lia.
  change (
    (if Z.eqb (n mod 10) 2 then 1 else 0) +
    (if Z.eqb ((n / 10) mod 10) 2 then 1 else 0) +
    (if Z.eqb ((n / 100) mod 10) 2 then 1 else 0) +
    (if Z.eqb ((n / 1000) mod 10) 2 then 1 else 0) +
    (if Z.eqb ((n / 10000) mod 10) 2 then 1 else 0) +
    (if Z.eqb ((n / 100000) mod 10) 2 then 1 else 0) =
    (if Z.eqb (n mod 10) 2 then 1 else 0) +
    ((if Z.eqb ((n / 10) mod 10) 2 then 1 else 0) +
    (if Z.eqb ((n / 100) mod 10) 2 then 1 else 0) +
    (if Z.eqb ((n / 1000) mod 10) 2 then 1 else 0) +
    (if Z.eqb ((n / 10000) mod 10) 2 then 1 else 0) +
    (if Z.eqb ((n / 100000) mod 10) 2 then 1 else 0) +
    (if Z.eqb ((n / 1000000) mod 10) 2 then 1 else 0))).
  assert (Hhigh : n / 1000000 = 0) by (apply Z.div_small; lia).
  rewrite Hhigh. cbn. ring.
Qed.

Lemma decimal_twos_zero__initialization_exits : DecimalTwos 0 = 0.
Proof.
  reflexivity.
Qed.

Lemma digit_statistics_empty__initialization_exits :
  forall left, DigitStatistics left (left - 1) 0.
Proof.
  intros left.
  unfold DigitStatistics.
  rewrite sum_Z_range_empty by lia.
  reflexivity.
Qed.

Lemma digit_statistics_snoc__interval_transition : forall l v a,
  l <= v ->
  DigitStatistics l (v - 1) a ->
  DigitStatistics l v (a + DecimalTwos v).
Proof.
  intros l v a Hlv Ha.
  unfold DigitStatistics in *.
  replace (v - 1 + 1) with v in Ha by lia.
  rewrite sum_Z_range_extend_right by exact Hlv.
  rewrite Ha.
  reflexivity.
Qed.
