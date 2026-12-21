From Stdlib Require Import ZArith List.
From MaxMinLib Require Import MaxMin.
Import ListNotations.
Local Open Scope Z_scope.

(* Single-case input domain from the statement. *)
Definition RatioPre (A B L : Z) : Prop :=
  1 <= A <= 1000000 /\ 1 <= B <= 1000000 /\
  1 <= L <= 100 /\ A <= L * B.

Definition RatioCandidate (A B L u v : Z) : Prop :=
  1 <= u <= L /\ 1 <= v <= L /\
  Z.gcd u v = 1 /\ u * B >= A * v.

(* A feasible incumbent is a lower bound for all feasible fractions in
   the lexicographic prefix strictly before (p,q). It need not belong to
   that prefix: the feasible initial incumbent L/1 also covers the empty
   prefix. This is a mathematical prefix property, not an execution log. *)
Definition RatioPrefixOptimal (A B L p q best_num best_den : Z) : Prop :=
  RatioCandidate A B L best_num best_den /\
  forall u v,
    RatioCandidate A B L u v ->
    (u < p \/ (u = p /\ v < q)) ->
    best_num * v <= u * best_den.

(* Fractions are ordered by cross multiplication; all candidates have
   positive denominators. The common subtraction A/B does not change
   which feasible fraction has the least error. *)
Definition RatioSpec (A B L u v : Z) : Prop :=
  min_value_of_subset
    (fun x y : Z * Z => fst x * snd y <= fst y * snd x)
    (fun c : Z * Z => RatioCandidate A B L (fst c) (snd c))
    (fun c : Z * Z => c) (u, v).

From Stdlib Require Import Lia Psatz.
Lemma ratio_cross_le_trans__prefix_steps :
  forall a b c d e f : Z,
    0 < b -> 0 < d -> 0 < f ->
    a * d <= c * b -> c * f <= e * d -> a * f <= e * b.
Proof.
  intros a b c d e f Hb Hd Hf Hac Hce.
  assert (H1 : a * d * f <= c * b * f).
  { apply Z.mul_le_mono_nonneg_r; lia. }
  assert (H2 : c * f * b <= e * d * b).
  { apply Z.mul_le_mono_nonneg_r; lia. }
  nia.
Qed.
