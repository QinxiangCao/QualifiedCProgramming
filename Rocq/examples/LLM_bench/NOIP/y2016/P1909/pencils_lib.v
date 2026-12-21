From Stdlib Require Import ZArith List.
From MaxMinLib Require Import MaxMin Interface.
Import ListNotations.
Local Open Scope Z_scope.

(** Signature: buy_pencils(n,q1,p1,q2,p2,q3,p3) returns an integer.
    Preconditions: all seven inputs are integers in [1,10000].
    Output: the least expenditure among all purchases of a nonnegative
    integer number of whole packs of exactly one available type, providing
    at least n pencils. The minimum includes an attainable purchase and a
    lower bound against every feasible purchase.

    The helper package_cost has the same purchasing semantics restricted
    to its single package type. Neither relation refers to the algorithm
    or to a ceiling-division formula. *)

Definition PackageMinimum (n quantity price out : Z) : Prop :=
  min_value_of_subset Z.le
    (fun packs : Z => 0 <= packs /\ n <= packs * quantity)
    (fun packs => packs * price) out.

Definition BuyingPencils (n q1 p1 q2 p2 q3 p3 out : Z) : Prop :=
  min_value_of_subset Z.le
    (fun cost : Z => exists quantity price packs : Z,
       ((quantity = q1 /\ price = p1) \/
        (quantity = q2 /\ price = p2) \/
        (quantity = q3 /\ price = p3)) /\
       0 <= packs /\ n <= packs * quantity /\ cost = packs * price)
    (fun cost => cost) out.

From Stdlib Require Import Lia.
Lemma package_minimum_ceil__package :
  forall n quantity price : Z,
    1 <= n -> 1 <= quantity -> 0 <= price ->
    PackageMinimum n quantity price
      (Z.quot (n + quantity - 1) quantity * price).
Proof.
  intros n quantity price Hn Hquantity Hprice.
  pose proof (Z.quot_pos (n + quantity - 1) quantity ltac:(lia) ltac:(lia)) as Hnonneg.
  pose proof (Z.quot_rem' (n + quantity - 1) quantity) as Hequation.
  pose proof (Z.rem_bound_pos (n + quantity - 1) quantity ltac:(lia) ltac:(lia)) as Hremainder.
  unfold PackageMinimum, min_value_of_subset, min_object_of_subset.
  exists (Z.quot (n + quantity - 1) quantity).
  split; [split | reflexivity].
  - split; nia.
  - intros packs [Hpacks Hfeasible].
    assert (Hleast : Z.quot (n + quantity - 1) quantity <= packs) by nia.
    nia.
Qed.
Lemma package_product_range__package :
  forall n quantity price : Z,
    1 <= n <= 10000 -> 1 <= quantity <= 10000 ->
    1 <= price <= 10000 ->
    0 <= Z.quot (n + quantity - 1) quantity * price <= 199990000.
Proof.
  intros n quantity price Hn Hquantity Hprice.
  pose proof (Z.quot_pos (n + quantity - 1) quantity ltac:(lia) ltac:(lia)) as Hnonneg.
  pose proof (Z.quot_rem' (n + quantity - 1) quantity) as Hequation.
  pose proof (Z.rem_bound_pos (n + quantity - 1) quantity ltac:(lia) ltac:(lia)) as Hremainder.
  assert (Hupper : Z.quot (n + quantity - 1) quantity <= 19999) by nia.
  nia.
Qed.
Lemma buying_pencils_of_minima__selection
    (n q1 p1 q2 p2 q3 p3 c1 c2 c3 out : Z) :
  PackageMinimum n q1 p1 c1 ->
  PackageMinimum n q2 p2 c2 ->
  PackageMinimum n q3 p3 c3 ->
  out <= c1 -> out <= c2 -> out <= c3 ->
  (out = c1 \/ out = c2 \/ out = c3) ->
  BuyingPencils n q1 p1 q2 p2 q3 p3 out.
Proof.
  unfold PackageMinimum, BuyingPencils,
    min_value_of_subset, min_object_of_subset.
  cbn.
  intros [k1 [[F1 B1] E1]] [k2 [[F2 B2] E2]]
    [k3 [[F3 B3] E3]] H1 H2 H3 Hchoice.
  exists out.
  split; [split | reflexivity].
  - destruct Hchoice as [Hchoice | [Hchoice | Hchoice]].
    + exists q1, p1, k1. split; [left; auto |].
      destruct F1. repeat split; lia.
    + exists q2, p2, k2. split; [right; left; auto |].
      destruct F2. repeat split; lia.
    + exists q3, p3, k3. split; [right; right; auto |].
      destruct F3. repeat split; lia.
  - intros cost [q [p [k [Htype [Hk [Hn Ecost]]]]]].
    destruct Htype as [[Eq Ep] | [[Eq Ep] | [Eq Ep]]];
      subst q p cost.
    + specialize (B1 k (conj Hk Hn)). lia.
    + specialize (B2 k (conj Hk Hn)). lia.
    + specialize (B3 k (conj Hk Hn)). lia.
Qed.
