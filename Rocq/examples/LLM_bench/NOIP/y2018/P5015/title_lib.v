From Stdlib Require Import ZArith List.
From AUXLib Require Import ListLib.
Import ListNotations.
Local Open Scope Z_scope.

(* The number of title characters other than a space or a line ending.
   CR (13) is the carriage-return component of a Windows line ending. *)
Definition TitleCount (s : list Z) : Z :=
  Zlength (filter (fun c => negb ((c =? 32) || (c =? 10) || (c =? 13))) s).

From Stdlib Require Import micromega.Lia.
Lemma TitleCount_prefix_step__character_step :
  forall (s : list Z) (i : Z),
    0 <= i < Zlength s ->
    TitleCount (sublist 0 (i + 1) s) =
      TitleCount (sublist 0 i s) +
      (if negb ((Znth i s 0 =? 32) || (Znth i s 0 =? 10) ||
                (Znth i s 0 =? 13)) then 1 else 0).
Proof.
  intros s i Hi.
  rewrite (sublist_split 0 (i + 1) i s) by lia.
  rewrite (@sublist_single Z 0 i s) by lia.
  unfold TitleCount.
  rewrite filter_app, Zlength_app.
  cbn [filter].
  destruct (negb ((Znth i s 0 =? 32) || (Znth i s 0 =? 10) ||
                  (Znth i s 0 =? 13)));
    rewrite ?Zlength_cons, ?Zlength_nil; lia.
Qed.
