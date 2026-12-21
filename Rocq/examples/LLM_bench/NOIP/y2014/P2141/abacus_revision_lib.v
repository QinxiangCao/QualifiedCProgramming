From Stdlib Require Import ZArith List.
From AUXLib Require Import ListLib.
From SumLib Require Import Sum ZRange.
Import ListNotations.
Local Open Scope Z_scope.

(** Input value domain, shared by contracts and loop progress. *)
Definition AbacusValues (l : list Z) : Prop :=
  Forall (fun x => 1 <= x <= 10000) l.

Definition AbacusPre (l : list Z) (n : Z) : Prop :=
  3 <= n <= 100 /\ Zlength l = n /\ NoDup l /\
  AbacusValues l.

(** Existence of two distinct summands, independent of search order. *)
Definition HasTwoSum (l : list Z) (target : Z) : Prop :=
  exists i j,
    0 <= i /\ i < j /\ j < Zlength l /\
    Znth i l 0 + Znth j l 0 = target.

(** A matching pair in the lexicographic prefix before (row, col).
    This is a finite search domain, independent of flags or execution history. *)
Definition PairSumBefore (l : list Z) (target row col : Z) : Prop :=
  exists u v,
    0 <= u /\ u < v /\ v < Zlength l /\
    (u < row \/ (u = row /\ v < col)) /\
    Znth u l 0 + Znth v l 0 = target.

(** Number of successful targets among the specified input prefix. *)
Definition AbacusCount (l : list Z) (upto : Z) : Z :=
  Sum.sum (fun k => 0 <= k < upto)
    (fun k => if prop_dec (HasTwoSum l (Znth k l 0)) then 1 else 0).

From Stdlib Require Import Lia.
Lemma abacus_count_zero__target_counting : forall l, AbacusCount l 0 = 0.
Proof.
  intro l. unfold AbacusCount. apply sum_Z_range_empty. lia.
Qed.
Lemma abacus_count_step__target_counting : forall l k,
  0 <= k ->
  AbacusCount l (k + 1) = AbacusCount l k +
    (if prop_dec (HasTwoSum l (Znth k l 0)) then 1 else 0).
Proof.
  intros l k Hk. unfold AbacusCount.
  apply sum_Z_range_extend_right. exact Hk.
Qed.

Lemma abacus_values_nth__value_bounds : forall (l : list Z) (k : Z),
  AbacusValues l -> 0 <= k < Zlength l ->
  1 <= Znth k l 0 <= 10000.
Proof.
  intros l k Hvalues Hk.
  unfold AbacusValues in Hvalues.
  eapply Forall_Znth_Zlength; eauto.
Qed.
