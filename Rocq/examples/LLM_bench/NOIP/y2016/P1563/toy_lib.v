From Stdlib Require Import ZArith List.
From AUXLib Require Export ListLib.
Import ListNotations.
Local Open Scope Z_scope.

(** Each instruction has a left/right direction and a positive displacement
    smaller than the circle.  The two input lists remain separate. *)
Definition ToyInstructions (n commands : Z) (turns lengths : list Z) : Prop :=
  forall j, 0 <= j < commands ->
    0 <= Znth j turns 0 <= 1 /\ 1 <= Znth j lengths 0 < n.

(** Original circle convention: indices increase counterclockwise.  Each
    finish is the canonical position obtained from start by the requested
    signed displacement modulo n.  The four input cases retain their
    original 0/1 encoding. *)
Definition ToyMove (n facing turn steps start finish : Z) : Prop :=
  0 <= start < n /\ 0 <= finish < n /\
  ((((facing = 0 /\ turn = 0) \/ (facing = 1 /\ turn = 1)) /\
     finish = (start - steps) mod n) \/
   (((facing = 0 /\ turn = 1) \/ (facing = 1 /\ turn = 0)) /\
     finish = (start + steps) mod n)).

(** Following a sequence of original commands means that there exists an
    ordered journey beginning at toy 0, with each adjacent pair satisfying
    the appropriate circle movement.  [commands] may also select an input
    prefix, so the loop and the final result use exactly the same meaning. *)
Definition Spec (n : Z) (orientation direction distance : list Z)
                (commands result : Z) : Prop :=
  exists journey : list Z,
    Zlength journey = commands + 1 /\
    Znth 0 journey 0 = 0 /\
    Znth commands journey 0 = result /\
    (forall j, 0 <= j <= commands -> 0 <= Znth j journey 0 < n) /\
    (forall j, 0 <= j < commands ->
      ToyMove n (Znth (Znth j journey 0) orientation 0)
        (Znth j direction 0) (Znth j distance 0)
        (Znth j journey 0) (Znth (j + 1) journey 0)).

From Stdlib Require Import Lia.
Lemma toy_spec_append__journey_transition :
  forall n faces turns lengths k p q,
    0 <= k -> Spec n faces turns lengths k p ->
    ToyMove n (Znth p faces 0) (Znth k turns 0) (Znth k lengths 0) p q ->
    Spec n faces turns lengths (k + 1) q.
Proof.
  intros n faces turns lengths k p q Hk
    [journey [Hlen [Hfirst [Hlast [Hrange Hmoves]]]]] Hmove.
  exists (journey ++ [q]).
  split.
  - rewrite Zlength_app_cons, Hlen. lia.
  - split.
    + rewrite app_Znth1 by lia. exact Hfirst.
    + split.
      * rewrite app_Znth2 by lia.
        replace (k + 1 - Zlength journey) with 0 by lia. reflexivity.
      * split.
        -- intros j Hj. destruct (Z_le_gt_dec j k) as [Hjk|Hjk].
           ++ rewrite app_Znth1 by lia. apply Hrange. lia.
           ++ assert (j = k + 1) by lia. subst j.
              rewrite app_Znth2 by lia.
              replace (k + 1 - Zlength journey) with 0 by lia.
              change (0 <= q < n). exact (proj1 (proj2 Hmove)).
        -- intros j Hj. destruct (Z_lt_ge_dec j k) as [Hjk|Hjk].
           ++ repeat rewrite app_Znth1 by lia. apply Hmoves. lia.
           ++ assert (j = k) by lia. subst j.
              rewrite (app_Znth1 0 journey [q] k) by lia.
              rewrite Hlast.
              rewrite app_Znth2 by lia.
              replace (k + 1 - Zlength journey) with 0 by lia.
              exact Hmove.
Qed.
Lemma toy_spec_zero__boundaries :
  forall n faces turns lengths,
    1 <= n -> Spec n faces turns lengths 0 0.
Proof.
  intros n faces turns lengths Hn.
  unfold Spec.
  exists [0].
  split; [reflexivity |].
  split; [reflexivity |].
  split; [reflexivity |].
  split.
  - intros j Hj.
    assert (j = 0) by lia.
    subst j. change (0 <= 0 < n). lia.
  - intros j Hj. lia.
Qed.

Lemma toy_move_clockwise_rem__journey_transition :
  forall n p s f t,
    0 < n -> 0 <= p < n -> 1 <= s < n ->
    0 <= f <= 1 -> 0 <= t <= 1 -> f = t ->
    ToyMove n f t s p (Z.rem (p + n - s) n).
Proof.
  intros n p s f t Hn Hp Hs Hf Ht Heq.
  rewrite Z.rem_mod_nonneg by lia.
  unfold ToyMove.
  split; [exact Hp |].
  split; [apply Z.mod_pos_bound; lia |].
  left. split.
  - assert (f = 0 \/ f = 1) as [H0 | H1] by lia.
    + left. split; lia.
    + right. split; lia.
  - replace (p + n - s) with ((p - s) + 1 * n) by lia.
    apply Z.mod_add. lia.
Qed.
Lemma toy_move_counterclockwise_rem__journey_transition :
  forall n p s f t,
    0 < n -> 0 <= p < n -> 1 <= s < n ->
    0 <= f <= 1 -> 0 <= t <= 1 -> f <> t ->
    ToyMove n f t s p (Z.rem (p + s) n).
Proof.
  intros n p s f t Hn Hp Hs Hf Ht Hneq.
  rewrite Z.rem_mod_nonneg by lia.
  unfold ToyMove.
  split; [exact Hp |].
  split; [apply Z.mod_pos_bound; lia |].
  right. split.
  - assert (f = 0 \/ f = 1) as [H0 | H1] by lia.
    + left. split; lia.
    + right. split; lia.
  - reflexivity.
Qed.
