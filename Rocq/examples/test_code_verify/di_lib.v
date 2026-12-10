From Stdlib Require Import ZArith Zquot Lia Psatz.
Require Export SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope Z_scope.

(* A and B are signed mathematical input values; Q and R are the values
   returned by a truncating division contract.  This connects the existing
   reconstruction/bound/sign relation to Coq's unique quotient and remainder,
   so separately computed quotient and remainder can be combined. *)
Lemma di_trunc_values : forall A B Q R : Z,
  A = Q * B + R -> Z.abs R < Z.abs B ->
  (R = 0 \/ same_sign R A) ->
  Q = Z.quot A B /\ R = Z.rem A B.
Proof.
  intros A B Q R Heq Hbound Hsign.
  apply Zquot_mod_unique_full.
  - apply Remainder_equiv. unfold Remainder_alt.
    split; [exact Hbound |].
    destruct Hsign as [Hz | Hsign].
    + subst R. lia.
    + unfold same_sign in Hsign. destruct Hsign as [[Hr Ha] | [Hr Ha]]; nia.
  - nia.
Qed.

(* Extract the truncating relation from the existing three-mode GMP contract.
   This lemma adds no assumption about the C implementation. *)
Lemma di_mpz_trunc_values : forall A B Q R : Z,
  mpz_div_qr_math GMP_DIV_TRUNC A B Q R ->
  Q = Z.quot A B /\ R = Z.rem A B.
Proof.
  intros A B Q R H.
  destruct H as [H | [H | H]].
  - destruct H as [_ [_ [Heq [Hbound Hsign]]]].
    apply di_trunc_values; assumption.
  - unfold mpz_div_qr_math_floor, GMP_DIV_TRUNC, GMP_DIV_FLOOR in H. lia.
  - unfold mpz_div_qr_math_ceil, GMP_DIV_TRUNC, GMP_DIV_CEIL in H. lia.
Qed.
