From Stdlib Require Import ZArith List.
From AUXLib Require Import ListLib.
Import ListNotations.
Local Open Scope Z_scope.

(** One dictionary access in the problem's abstract FIFO cache.  The queue is
    ordered from oldest to newest.  A hit does not refresh insertion order. *)
Definition FIFOAccess (capacity : Z) (state : list Z * Z) (word : Z)
    : list Z * Z :=
  let '(queue, lookups) := state in
  if in_dec Z.eq_dec word queue then (queue, lookups)
  else ((if Z.ltb (Zlength queue) capacity then queue
         else sublist 1 (Zlength queue) queue) ++ [word], lookups + 1).

(** Translation starts with an empty cache and zero dictionary lookups.
    This fold is over the article, independent of any concrete memory layout. *)
Definition FIFOAfter (capacity : Z) (article : list Z) : list Z * Z :=
  fold_left (FIFOAccess capacity) article ([], 0).

Definition FIFOCache (capacity : Z) (article : list Z) : list Z :=
  fst (FIFOAfter capacity article).

Definition FIFOLookups (capacity : Z) (article : list Z) : Z :=
  snd (FIFOAfter capacity article).

From Stdlib Require Import Lia.
Lemma FIFOAfter_snoc__fifo_transitions : forall capacity article word,
  FIFOAfter capacity (article ++ [word]) =
  FIFOAccess capacity (FIFOAfter capacity article) word.
Proof.
  intros. unfold FIFOAfter. rewrite fold_left_app. reflexivity.
Qed.
Lemma FIFOAfter_pair__fifo_transitions : forall capacity article,
  FIFOAfter capacity article =
  (FIFOCache capacity article, FIFOLookups capacity article).
Proof.
  intros. unfold FIFOCache, FIFOLookups.
  destruct (FIFOAfter capacity article). reflexivity.
Qed.
Lemma fifo_prefix_snoc__fifo_transitions : forall (xs : list Z) p,
  0 <= p < Zlength xs ->
  sublist 0 (p + 1) xs = sublist 0 p xs ++ [Znth p xs 0].
Proof.
  intros xs p Hp. rewrite (sublist_split 0 (p+1) p xs) by lia.
  rewrite (sublist_single 0 p xs) by lia. reflexivity.
Qed.
Lemma fifo_window_append__fifo_transitions : forall (xs : list Z) word h,
  0 <= h <= Zlength xs ->
  sublist h (Zlength xs + 1) (xs ++ [word]) =
  sublist h (Zlength xs) xs ++ [word].
Proof.
  intros xs word h Hh.
  rewrite (sublist_split h (Zlength xs+1) (Zlength xs) (xs++[word])).
  - rewrite sublist_split_app_l by lia.
    rewrite (sublist_split_app_r (Zlength xs) (Zlength xs+1) (Zlength xs) xs [word]) by lia.
    replace (Zlength xs - Zlength xs) with 0 by lia.
    replace (Zlength xs + 1 - Zlength xs) with 1 by lia.
    reflexivity.
  - lia.
  - rewrite Zlength_app_cons. lia.
Qed.
Lemma fifo_window_drop__fifo_transitions : forall (xs : list Z) h t,
  0 <= h < t -> t <= Zlength xs ->
  sublist 1 (Zlength (sublist h t xs)) (sublist h t xs) =
  sublist (h + 1) t xs.
Proof.
  intros xs h t Hht Ht.
  rewrite Zlength_sublist by lia.
  rewrite Zsublist_Zsublist by lia.
  replace (1+h) with (h+1) by lia.
  replace (t-h+h) with t by lia. reflexivity.
Qed.
Lemma scan_membership_step__scan_preservation :
  forall (xs : list Z) h s w,
  0 <= h <= s -> s < Zlength xs ->
  (In w (sublist h (s + 1) xs) <->
   In w (sublist h s xs) \/ w = Znth s xs 0).
Proof.
  intros xs h s w Hhs Hs.
  rewrite (sublist_split h (s + 1) s xs) by lia.
  rewrite (sublist_single 0 s xs) by lia.
  rewrite in_app_iff. simpl. intuition congruence.
Qed.
