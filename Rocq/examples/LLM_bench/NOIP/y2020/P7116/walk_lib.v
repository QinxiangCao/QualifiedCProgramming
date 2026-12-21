From Stdlib Require Import ZArith List.
From AUXLib Require Import ListLib.
From SumLib Require Import ZRange.
Import ListNotations.
Local Open Scope Z_scope.

Definition power_mod (base exponent : Z) : Z :=
  Z.pow base exponent mod 1000000007.

(** The input route defines the actual displacement after t executed moves. *)
Definition walk_displacement (dims moves : list Z) (n t axis : Z) : Z :=
  fold_right Z.add 0
    (map (fun s => if Z.eqb (Znth (s mod n) dims 0) (axis + 1)
                   then Znth (s mod n) moves 0 else 0) (Zrange 0 t)).

Definition walk_starts (widths : list Z) : list (list Z) :=
  fold_right (fun w points =>
    flat_map (fun a => map (cons a) points) (Zrange 1 (w + 1))) [[]] widths.

Definition walk_survives (widths dims moves start : list Z) (n t : Z) : Prop :=
  forall axis u, 0 <= axis < Zlength widths -> 0 <= u <= t ->
    1 <= Znth axis start 0 + walk_displacement dims moves n u axis <=
         Znth axis widths 0.

Definition walk_first_exit (widths dims moves : list Z) (n : Z)
    (start : list Z) (t : Z) : Prop :=
  1 <= t /\ walk_survives widths dims moves start n (t - 1) /\
  ~ walk_survives widths dims moves start n t.

Definition WalkSpec (widths dims moves : list Z) (n out : Z) : Prop :=
  (out = -1 /\ exists start, In start (walk_starts widths) /\
       forall t, 0 <= t -> walk_survives widths dims moves start n t) \/
  (exists exits, Forall2 (walk_first_exit widths dims moves n)
                         (walk_starts widths) exits /\
       out = ListLib.sum exits mod 1000000007).

(** Extrema include time zero and every intermediate position, not only the endpoint. *)
Definition WalkExtrema (dims moves : list Z) (n upto axes : Z)
    (pos lows highs : list Z) : Prop :=
  forall axis, 0 <= axis < axes ->
    Znth axis pos 0 = walk_displacement dims moves n upto axis /\
    -upto <= Znth axis lows 0 <= 0 /\ 0 <= Znth axis highs 0 <= upto /\
    (forall u, 0 <= u <= upto ->
       Znth axis lows 0 <= walk_displacement dims moves n u axis <= Znth axis highs 0) /\
    (exists u, 0 <= u <= upto /\ walk_displacement dims moves n u axis = Znth axis lows 0) /\
    (exists u, 0 <= u <= upto /\ walk_displacement dims moves n u axis = Znth axis highs 0).

Definition walk_axis_count (widths dims moves : list Z) (n t axis : Z) : Z :=
  Zlength (filter (fun a => if Sum.prop_dec
    (forall u, 0 <= u <= t ->
      1 <= a + walk_displacement dims moves n u axis <= Znth axis widths 0)
      then true else false) (Zrange 1 (Znth axis widths 0 + 1))).

Definition walk_survival_count (widths dims moves : list Z) (n t axes : Z) : Z :=
  fold_right Z.mul 1
    (map (walk_axis_count widths dims moves n t) (Zrange 0 axes)).

(** Contributions for residues in [0,upto); the finite bound is proved from drift. *)
Definition walk_residue_sum (widths dims moves : list Z) (n upto : Z) : Z :=
  fold_right Z.add 0 (map (fun r => fold_right Z.add 0
    (map (fun q => walk_survival_count widths dims moves n (q*n+r) (Zlength widths))
         (Zrange 0 1000000002))) (Zrange 0 upto)).

Definition affine_product (constants decreases : list Z) (t axes : Z) : Z :=
  fold_right Z.mul 1 (map (fun axis =>
    Znth axis constants 0 - Znth axis decreases 0 * t) (Zrange 0 axes)).

Definition affine_sum (constants decreases : list Z) (axes last : Z) : Z :=
  fold_right Z.add 0
    (map (fun t => affine_product constants decreases t axes) (Zrange 0 (last+1))).

Definition small_factorial (i : Z) : Z :=
  fold_right Z.mul 1 (Zrange 1 (i+1)).

Definition FactorialInverses (inverses : list Z) (upto : Z) : Prop :=
  forall i, 0 <= i < upto ->
    0 <= Znth i inverses 0 < 1000000007 /\
    Znth i inverses 0 = Z.pow (small_factorial i) 1000000005 mod 1000000007 /\
    (small_factorial i * Znth i inverses 0) mod 1000000007 = 1.

Definition interpolation_product (x lo hi : Z) : Z :=
  fold_right Z.mul 1 (map (fun i => x-i) (Zrange lo hi)).

Definition interpolation_term (values inverses : list Z) (degree x i : Z) : Z :=
  (Znth i values 0 * interpolation_product x 0 i *
   interpolation_product x (i+1) (degree+1) *
   Znth i inverses 0 * Znth (degree-i) inverses 0 *
   (if Z.even (degree-i) then 1 else -1)) mod 1000000007.

Definition interpolation_sum (values inverses : list Z) (degree x upto : Z) : Z :=
  fold_right Z.add 0
    (map (interpolation_term values inverses degree x) (Zrange 0 upto)).

(** Each completed dimension describes the number of starts surviving qn+r.
    For q>=1 this is an affine factor indexed by t=q-1. *)
Definition WalkFactors (widths dims moves : list Z) (n r upto : Z)
    (constants decreases : list Z) : Prop :=
  forall axis, 0 <= axis < upto ->
    -1000000 <= Znth axis constants 0 <= 1000000000 /\
    0 <= Znth axis decreases 0 <= 500000 /\
    (forall t, 0 <= t ->
      walk_axis_count widths dims moves n ((t+1)*n+r) axis =
      Z.max 0 (Znth axis constants 0 - Znth axis decreases 0*t)).

Definition WalkFlags (widths deltas lows highs : list Z)
    (upto stationary survivors : Z) : Prop :=
  (stationary = 1 <-> forall axis, 0 <= axis < upto -> Znth axis deltas 0 = 0) /\
  (survivors = 1 <-> forall axis, 0 <= axis < upto ->
    Znth axis highs 0 - Znth axis lows 0 < Znth axis widths 0).

Definition WalkHorizon (constants decreases : list Z) (upto initial valid last : Z) : Prop :=
  0 <= last <= 1000000000 /\ (valid = 0 \/ valid = 1) /\
  (valid = 1 <-> initial = 1 /\ forall axis, 0 <= axis < upto -> 0 < Znth axis constants 0) /\
  (valid = 1 -> forall t, 0 <= t ->
    ((forall axis, 0 <= axis < upto ->
       0 < Znth axis constants 0 - Znth axis decreases 0*t) <->
       (t <= last \/ (1000000000 <= t /\ forall axis,
          0 <= axis < upto -> Znth axis decreases 0 = 0)))).
