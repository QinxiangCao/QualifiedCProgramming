From Stdlib Require Import ZArith List.
From MaxMinLib Require Import MaxMin Interface.
Import ListNotations.
Local Open Scope Z_scope.

(** The requested least positive solution, independently of its computation. *)
Definition LeastPositiveInverse (a b answer : Z) : Prop :=
  min_value_of_subset Z.le
    (fun x : Z => 0 < x /\ (a * x) mod b = 1)
    (fun x => x) answer.

From Stdlib Require Import Lia Psatz.
From Stdlib Require Import Lia Ring.
From Stdlib Require Import Psatz.
Lemma least_positive_inverse_of_residue__inverse_final_result :
  forall a b x : Z,
    2 <= b -> 0 <= x < b -> (a * x) mod b = 1 ->
    LeastPositiveInverse a b x.
Proof.
  intros a b x Hb Hrange Hx.
  assert (Hpositive : 0 < x).
  { destruct (Z.eq_dec x 0) as [Hz | Hz]; [subst x | lia].
    rewrite Z.mul_0_r, Z.mod_0_l in Hx by lia. lia. }
  unfold LeastPositiveInverse, min_value_of_subset, min_object_of_subset.
  exists x. split; [split | reflexivity].
  - split; assumption.
  - intros y [Hypos Hy].
    assert (Hresidue : y mod b = x).
    { transitivity ((y * (a * x)) mod b).
      - rewrite Z.mul_mod by lia.
        rewrite Hx, Z.mul_1_r, Z.mod_mod by lia.
        reflexivity.
      - replace (y * (a * x)) with (x * (a * y)) by ring.
        rewrite Z.mul_mod by lia.
        rewrite Hy, Z.mul_1_r, Z.mod_mod by lia.
        apply Z.mod_small. exact Hrange. }
    pose proof (Z.mod_le y b ltac:(lia) ltac:(lia)) as Hle.
    lia.
Qed.
Lemma inverse_remainder_congruence__inverse_transitions :
  forall a b r0 r1 x0 x1 : Z,
  0 < b -> 0 <= r0 -> 0 < r1 ->
  (a * x0) mod b = r0 mod b ->
  (a * x1) mod b = r1 mod b ->
  (a * (x0 - ((x1 * (r0 / r1)) mod b))) mod b =
  (r0 mod r1) mod b.
Proof.
  intros a b r0 r1 x0 x1 Hb Hr0 Hr1 H0 H1.
  rewrite Z.mul_sub_distr_l.
  rewrite Zminus_mod by lia.
  rewrite Z.mul_mod_idemp_r by lia.
  replace (a * (x1 * (r0 / r1))) with ((a * x1) * (r0 / r1)) by ring.
  rewrite (Z.mul_mod (a * x1) (r0 / r1) b) by lia.
  rewrite H0, H1.
  rewrite <- Z.mul_mod by lia.
  rewrite <- Zminus_mod by lia.
  f_equal.
  pose proof (Z.div_mod r0 r1 ltac:(lia)).
  nia.
Qed.
Lemma modular_halving_step__product_wrapped :
  forall m r x y q e c : Z,
  0 < m -> y = 2*q+e ->
  Z.modulo ((r+x*e-c*m)+(2*x-m)*q) m = Z.modulo (r+x*y) m.
Proof.
  intros m r x y q e c Hm Hy.
  replace ((r+x*e-c*m)+(2*x-m)*q)
    with ((r+x*y)+(-c-q)*m) by (rewrite Hy; ring).
  apply Z.mod_add. lia.
Qed.
Lemma modular_halving_step__product_plain : forall m r x y q e c : Z,
  0 < m -> y = 2*q+e ->
  Z.modulo ((r+x*e-c*m)+(2*x)*q) m = Z.modulo (r+x*y) m.
Proof.
  intros m r x y q e c Hm Hy.
  subst y.
  replace ((r+x*e-c*m)+(2*x)*q)
    with ((r+x*(2*q+e))+(-c)*m) by ring.
  rewrite Z.mod_add by lia.
  reflexivity.
Qed.
