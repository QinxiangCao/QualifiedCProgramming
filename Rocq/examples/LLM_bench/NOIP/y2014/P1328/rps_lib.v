From Stdlib Require Import ZArith List.
From AUXLib Require Import ListLib.
From SumLib Require Import Sum ZRange.
Import ListNotations.
Local Open Scope Z_scope.

(* The numeric move encoding is the one given by the statement. *)
Definition RPSPoint (x y : Z) : Z :=
  match x, y with
  | 0, 2 | 0, 3 | 1, 0 | 1, 3 | 2, 1
  | 2, 4 | 3, 2 | 3, 4 | 4, 0 | 4, 1 => 1
  | _, _ => 0
  end.

(* The player's move in round t is its periodic list observation.
   The opponent's list may have a different period. *)
Definition PeriodicScore (rounds : Z) (player opponent : list Z) : Z :=
  Sum.sum (fun t : Z => 0 <= t < rounds)
    (fun t => RPSPoint (Znth (t mod Zlength player) player 0)
                      (Znth (t mod Zlength opponent) opponent 0)).

Definition RPSPre (n : Z) (a b : list Z) : Prop :=
  1 <= n <= 200 /\
  1 <= Zlength a <= 200 /\ 1 <= Zlength b <= 200 /\
  Forall (fun x => 0 <= x <= 4) a /\
  Forall (fun x => 0 <= x <= 4) b.

Definition RPSSpec (n : Z) (a b : list Z) (score_a score_b : Z) : Prop :=
  score_a = PeriodicScore n a b /\
  score_b = PeriodicScore n b a.

Lemma periodic_score_step__score_transition : forall (a b : list Z) t,
  0 <= t ->
  PeriodicScore (t + 1) a b = PeriodicScore t a b +
    RPSPoint (Znth (t mod Zlength a) a 0)
             (Znth (t mod Zlength b) b 0).
Proof.
  intros a b t Ht.
  unfold PeriodicScore.
  exact (sum_Z_range_extend_right 0 t
    (fun k => RPSPoint (Znth (k mod Zlength a) a 0)
                       (Znth (k mod Zlength b) b 0)) Ht).
Qed.
Lemma periodic_score_zero__initialization : forall (a b : list Z),
  PeriodicScore 0 a b = 0.
Proof.
  intros a b.
  unfold PeriodicScore.
  apply sum_Z_range_empty.
  apply Z.le_refl.
Qed.
