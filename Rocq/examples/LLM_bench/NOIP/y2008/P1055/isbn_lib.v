From Stdlib Require Export ZArith List.
From AUXLib Require Export ListLib.
Import ListNotations.
Local Open Scope Z_scope.

(** The ISBN check character is the residue modulo 11 of the nine
    successive digits weighted by 1,...,9, with residue 10 encoded as X. *)
Definition ISBNChecksum (s : list Z) : Z :=
  let residue :=
    ((Znth 0 s 0 - 48) + 2 * (Znth 2 s 0 - 48) +
     3 * (Znth 3 s 0 - 48) + 4 * (Znth 4 s 0 - 48) +
     5 * (Znth 6 s 0 - 48) + 6 * (Znth 7 s 0 - 48) +
     7 * (Znth 8 s 0 - 48) + 8 * (Znth 9 s 0 - 48) +
     9 * (Znth 10 s 0 - 48)) mod 11 in
  if Z.eqb residue 10 then 88 else 48 + residue.

(** Precise contents of the caller-owned 14 bytes, including the output
    string's terminator and the preserved tail of the Right branch. *)
Definition ISBNResult (before after : list Z) : Prop :=
  (Znth 12 before 0 = ISBNChecksum before /\
   after = [82;105;103;104;116;0] ++ sublist 6 14 before /\
   Znth 5 after 0 = 0) \/
  (Znth 12 before 0 <> ISBNChecksum before /\
   after = replace_Znth 12 (ISBNChecksum before) before /\
   Znth 13 after 0 = 0).

From Stdlib Require Import Lia.
Lemma right_prefix_contents__right_result (l : list Z) :
  Zlength l = 14 ->
  replace_Znth 5 0 (replace_Znth 4 116 (replace_Znth 3 104
    (replace_Znth 2 103 (replace_Znth 1 105 (replace_Znth 0 82 l))))) =
  [82;105;103;104;116;0] ++ sublist 6 14 l.
Proof.
  intros Hlen.
  do 6 (destruct l as [|? l];
    [rewrite ?Zlength_cons, Zlength_nil in Hlen; lia|]).
  assert (Htail : length l = 8%nat).
  { rewrite !Zlength_cons in Hlen.
    rewrite Zlength_correct in Hlen. lia. }
  change ([82;105;103;104;116;0] ++ l = [82;105;103;104;116;0] ++ firstn 8 l).
  rewrite <- Htail, firstn_all. reflexivity.
Qed.
Lemma isbn_weighted_nonnegative__right_result (l : list Z) :
  (forall i : Z, (0 <= i < 11 /\ i <> 1) /\ i <> 5 ->
    48 <= Znth i l 0 <= 57) ->
  0 <= (Znth 0 l 0 - 48) + 2 * (Znth 2 l 0 - 48) +
    3 * (Znth 3 l 0 - 48) + 4 * (Znth 4 l 0 - 48) +
    5 * (Znth 6 l 0 - 48) + 6 * (Znth 7 l 0 - 48) +
    7 * (Znth 8 l 0 - 48) + 8 * (Znth 9 l 0 - 48) +
    9 * (Znth 10 l 0 - 48).
Proof.
  intros Hdigits.
  pose proof (Hdigits 0 ltac:(lia)) as H0.
  pose proof (Hdigits 2 ltac:(lia)) as H2.
  pose proof (Hdigits 3 ltac:(lia)) as H3.
  pose proof (Hdigits 4 ltac:(lia)) as H4.
  pose proof (Hdigits 6 ltac:(lia)) as H6.
  pose proof (Hdigits 7 ltac:(lia)) as H7.
  pose proof (Hdigits 8 ltac:(lia)) as H8.
  pose proof (Hdigits 9 ltac:(lia)) as H9.
  pose proof (Hdigits 10 ltac:(lia)) as H10.
  lia.
Qed.
