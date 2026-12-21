From Stdlib Require Import ZArith List.
From AUXLib Require Import ListLib.
From SumLib Require Import Sum ZRange.
From MaxMinLib Require Import MaxMin Interface.
Import ListNotations.
Local Open Scope Z_scope.

(* The two forces in the problem after both reinforcements have arrived. *)
Definition DragonMorale (s : list Z)
    (n middle first reinforcement available camp : Z) : Z :=
  Sum.sum (fun j : Z => 1 <= j < middle)
      (fun j => Znth j s 0 * (middle - j)) +
  (if first <? middle then reinforcement * (middle - first) else 0) +
  (if camp <? middle then available * (middle - camp) else 0).

Definition TigerMorale (s : list Z)
    (n middle first reinforcement available camp : Z) : Z :=
  Sum.sum (fun j : Z => middle + 1 <= j < n + 1)
      (fun j => Znth j s 0 * (j - middle)) +
  (if middle <? first then reinforcement * (first - middle) else 0) +
  (if middle <? camp then available * (camp - middle) else 0).

Definition MoraleGap (s : list Z)
    (n middle first reinforcement available camp : Z) : Z :=
  Z.abs (DragonMorale s n middle first reinforcement available camp -
         TigerMorale s n middle first reinforcement available camp).

(* Restricting candidate camps to [1,limit] also describes a searched prefix.
   The objective still uses every input camp and both original forces. *)
Definition LeastGapCamp (s : list Z)
    (n middle first reinforcement available limit answer : Z) : Prop :=
  1 <= answer <= limit /\
  min_value_of_subset Z.le (fun camp : Z => 1 <= camp <= limit)
    (MoraleGap s n middle first reinforcement available)
    (MoraleGap s n middle first reinforcement available answer) /\
  (forall camp : Z, 1 <= camp <= limit ->
    MoraleGap s n middle first reinforcement available camp =
    MoraleGap s n middle first reinforcement available answer ->
    answer <= camp).

(* A mathematical partial signed force, rather than an execution trace. *)
Definition PartialBalance (s : list Z)
    (middle first reinforcement upto : Z) : Z :=
  reinforcement * (middle - first) +
  Sum.sum (fun j : Z => 1 <= j < upto)
      (fun j => Znth j s 0 * (middle - j)).

From Stdlib Require Import micromega.Lia Psatz.
From Stdlib Require Import Lia Psatz.
Lemma PartialBalance_step__weighted_prefix :
  forall s middle first reinforcement i,
    1 <= i ->
    PartialBalance s middle first reinforcement (i + 1) =
    PartialBalance s middle first reinforcement i +
      Znth i s 0 * (middle - i).
Proof.
  intros s middle first reinforcement i Hi.
  unfold PartialBalance.
  rewrite sum_Z_range_extend_right by lia.
  ring.
Qed.
Lemma PartialBalance_bound__weighted_prefix :
  forall s n middle first reinforcement upto,
    3 <= n <= 100000 ->
    1 < middle < n ->
    1 <= first <= n ->
    1 <= reinforcement <= 1000000000 ->
    (forall j, 1 <= j <= n -> 1 <= Znth j s 0 <= 1000000000) ->
    1 <= upto <= n + 1 ->
    -5000100000000000000 <=
      PartialBalance s middle first reinforcement upto <=
    5000100000000000000.
Proof.
  intros s n middle first reinforcement upto Hn Hmiddle Hfirst Hr Hs Hu.
  assert (Hupper : forall k : nat,
    2 * Sum.sum (fun j : Z => 1 <= j < Z.of_nat k + 1)
      (fun j => 1000000000 * (n - j)) =
    1000000000 * Z.of_nat k * (2 * n - Z.of_nat k - 1)).
  {
    induction k as [|k IH].
    - rewrite sum_Z_range_empty by lia. ring.
    - rewrite Nat2Z.inj_succ.
      replace (Z.succ (Z.of_nat k) + 1) with ((Z.of_nat k + 1) + 1) by lia.
      rewrite sum_Z_range_extend_right by lia.
      rewrite Z.mul_add_distr_l, IH.
      replace (Z.succ (Z.of_nat k)) with (Z.of_nat k + 1) by lia. ring.
  }
  assert (Hlower : forall k : nat,
    2 * Sum.sum (fun j : Z => 1 <= j < Z.of_nat k + 1)
      (fun j => -1000000000 * (j - 1)) =
    -1000000000 * Z.of_nat k * (Z.of_nat k - 1)).
  {
    induction k as [|k IH].
    - rewrite sum_Z_range_empty by lia. ring.
    - rewrite Nat2Z.inj_succ.
      replace (Z.succ (Z.of_nat k) + 1) with ((Z.of_nat k + 1) + 1) by lia.
      rewrite sum_Z_range_extend_right by lia.
      rewrite Z.mul_add_distr_l, IH.
      replace (Z.succ (Z.of_nat k)) with (Z.of_nat k + 1) by lia. ring.
  }
  pose proof (sum_Z_range_le 1 upto
    (fun j => Znth j s 0 * (middle - j))
    (fun j => 1000000000 * (n - j))) as U.
  specialize (U ltac:(intros j Hj; pose proof (Hs j ltac:(lia)) as Hjv;
    destruct (Z_le_gt_dec middle j); nia)).
  pose proof (sum_Z_range_le 1 upto
    (fun j => -1000000000 * (j - 1))
    (fun j => Znth j s 0 * (middle - j))) as L.
  specialize (L ltac:(intros j Hj; pose proof (Hs j ltac:(lia)) as Hjv;
    destruct (Z_le_gt_dec middle j); nia)).
  specialize (Hupper (Z.to_nat (upto - 1))).
  specialize (Hlower (Z.to_nat (upto - 1))).
  rewrite Z2Nat.id in Hupper, Hlower by lia.
  replace (upto - 1 + 1) with upto in Hupper, Hlower by lia.
  assert (Hsquare : n * n <= 10000000000) by nia.
  assert (Htail : 0 <= (n - (upto - 1)) * (n - (upto - 1) - 1)).
  { destruct (Z.eq_dec (n - (upto - 1)) 0); nia. }
  assert (Hinitial : -100000000000000 <= reinforcement * (middle - first)
      <= 100000000000000) by nia.
  unfold PartialBalance.
  split; nia.
Qed.
Lemma signed_added_force__morale_search : forall p middle amount,
  (if p <? middle then amount * (middle - p) else 0) -
  (if middle <? p then amount * (p - middle) else 0) =
  amount * (middle - p).
Proof.
  intros p middle amount.
  destruct (Z.ltb_spec p middle); destruct (Z.ltb_spec middle p);
    try lia; try ring.
  assert (p = middle) by lia. subst p. ring.
Qed.
Lemma MoraleGap_signed_balance__morale_search :
  forall s n middle first reinforcement available camp,
    1 < middle < n -> 1 <= first <= n -> 1 <= camp <= n ->
    MoraleGap s n middle first reinforcement available camp =
    Z.abs (PartialBalance s middle first reinforcement (n + 1) +
           available * (middle - camp)).
Proof.
  intros s n middle first reinforcement available camp Hmiddle Hfirst Hcamp.
  assert (Hsum :
    Sum.sum (fun j : Z => 1 <= j < n + 1)
      (fun j => Znth j s 0 * (middle - j)) =
    Sum.sum (fun j : Z => 1 <= j < middle)
      (fun j => Znth j s 0 * (middle - j)) -
    Sum.sum (fun j : Z => middle + 1 <= j < n + 1)
      (fun j => Znth j s 0 * (j - middle))).
  {
    rewrite (sum_Z_range_split 1 middle (n + 1)) by lia.
    rewrite (sum_Z_range_split middle (middle + 1) (n + 1)) by lia.
    rewrite sum_Z_range_single.
    replace (Znth middle s 0 * (middle - middle)) with 0 by ring.
    assert (Htail :
      Sum.sum (fun j : Z => middle + 1 <= j < n + 1)
        (fun j => Znth j s 0 * (middle - j)) =
      - Sum.sum (fun j : Z => middle + 1 <= j < n + 1)
        (fun j => Znth j s 0 * (j - middle))).
    {
      rewrite <- sum_opp.
      apply sum_Z_range_ext. intros j Hj. ring.
    }
    rewrite Htail. ring.
  }
  unfold MoraleGap, DragonMorale, TigerMorale, PartialBalance.
  rewrite Hsum.
  f_equal.
  pose proof (signed_added_force__morale_search first middle reinforcement) as Hfirstforce.
  pose proof (signed_added_force__morale_search camp middle available) as Hcampforce.
  lia.
Qed.
Lemma LeastGapCamp_singleton__morale_search :
  forall s n middle first reinforcement available,
    LeastGapCamp s n middle first reinforcement available 1 1.
Proof.
  intros. unfold LeastGapCamp, min_value_of_subset, min_object_of_subset.
  split; [lia |]. split.
  - exists 1. split.
    + split; [change (1 <= 1 <= 1); lia |]. intros camp Hcamp.
      change (1 <= camp <= 1) in Hcamp.
      assert (camp = 1) by lia. subst camp. lia.
    + reflexivity.
  - intros camp Hcamp Heq. lia.
Qed.
Lemma LeastGapCamp_extend_strict__morale_search :
  forall s n middle first reinforcement available i answer,
    2 <= i ->
    LeastGapCamp s n middle first reinforcement available (i - 1) answer ->
    MoraleGap s n middle first reinforcement available i <
    MoraleGap s n middle first reinforcement available answer ->
    LeastGapCamp s n middle first reinforcement available i i.
Proof.
  intros s n middle first reinforcement available i answer Hi Hold Hstrict.
  unfold LeastGapCamp, min_value_of_subset, min_object_of_subset in *.
  destruct Hold as [Ha [[x [[Hx Hmin] Heq]] Htie]].
  assert (Hlower : forall camp, 1 <= camp <= i - 1 ->
    MoraleGap s n middle first reinforcement available answer <=
    MoraleGap s n middle first reinforcement available camp).
  { intros camp Hcamp. specialize (Hmin camp Hcamp). lia. }
  split; [lia |]. split.
  - exists i. split.
    + split; [change (1 <= i <= i); lia |]. intros camp Hcamp.
      change (1 <= camp <= i) in Hcamp.
      destruct (Z.eq_dec camp i) as [Hequal | Hneq].
      * subst camp. lia.
      * specialize (Hlower camp ltac:(lia)). lia.
    + reflexivity.
  - intros camp Hcamp Hequal.
    destruct (Z.eq_dec camp i) as [Hequal' | Hneq].
    + lia.
    + specialize (Hlower camp ltac:(lia)). lia.
Qed.
Lemma LeastGapCamp_extend_keep__morale_search :
  forall s n middle first reinforcement available i answer,
    2 <= i ->
    LeastGapCamp s n middle first reinforcement available (i - 1) answer ->
    MoraleGap s n middle first reinforcement available answer <=
    MoraleGap s n middle first reinforcement available i ->
    LeastGapCamp s n middle first reinforcement available i answer.
Proof.
  intros s n middle first reinforcement available i answer Hi Hold Hkeep.
  unfold LeastGapCamp, min_value_of_subset, min_object_of_subset in *.
  destruct Hold as [Ha [[x [[Hx Hmin] Heq]] Htie]].
  assert (Hlower : forall camp, 1 <= camp <= i - 1 ->
    MoraleGap s n middle first reinforcement available answer <=
    MoraleGap s n middle first reinforcement available camp).
  { intros camp Hcamp. specialize (Hmin camp Hcamp). lia. }
  split; [lia |]. split.
  - exists answer. split.
    + split; [change (1 <= answer <= i); lia |]. intros camp Hcamp.
      change (1 <= camp <= i) in Hcamp.
      destruct (Z.eq_dec camp i) as [Hequal | Hneq].
      * subst camp. exact Hkeep.
      * apply Hlower. lia.
    + reflexivity.
  - intros camp Hcamp Hequal.
    destruct (Z.eq_dec camp i) as [Hequal' | Hneq].
    + lia.
    + apply Htie; [lia | exact Hequal].
Qed.
