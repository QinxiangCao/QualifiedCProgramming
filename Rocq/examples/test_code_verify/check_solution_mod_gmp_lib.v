From Stdlib Require Import ZArith List.
Import ListNotations.
Local Open Scope Z_scope.

Require Export SimpleC.EE.Applications_human.gmp.ge.ge_gmp_lib.

(* Reuse aug_solution_mod for arbitrary candidate vectors. The Boolean result
   is true exactly when all original augmented equations hold modulo p.
   No case-local predicate or assumption that the candidate is a solution. *)

From Stdlib Require Import Lia.
Lemma substitution_dot_step__substitution_math : forall l lx n M X i j,
  rep_matrix l n (n+1) M -> rep_vector lx n X ->
  0 <= i < n -> 0 <= j < n ->
  dot_prod M (vector_as_col X) i 0 (j+1) =
  dot_prod M (vector_as_col X) i 0 j +
  Positional.Znth (i*(n+1)+j) l 0 * Positional.Znth j lx 0.
Proof.
  intros l lx n M X i j HM HX Hi Hj.
  rewrite dot_prod_step by lia.
  destruct HX as [_ [_ HX]].
  rewrite (HX j Hj).
  pose proof (rep_matrix_nth l n (n+1) M i j HM Hi ltac:(lia)) as HE.
  unfold row_major_index in HE. rewrite HE. reflexivity.
Qed.
Lemma substitution_residue__substitution_math : forall p n i l M X,
  2 <= p -> 0 <= i < n -> rep_matrix l n (n+1) M ->
  mat_mod p n (n+1) M -> gauss_success p n M X ->
  dot_prod M (vector_as_col X) i 0 n mod p =
  Positional.Znth (i*(n+1)+n) l 0.
Proof.
  intros p n i l M X Hp Hi HM Hmod [_ [_ Hsol]].
  pose proof (rep_matrix_nth l n (n+1) M i n HM Hi ltac:(lia)) as HE.
  unfold row_major_index in HE. rewrite HE.
  unfold aug_linear_lhs in Hsol. rewrite (Hsol i Hi).
  apply Z.mod_small. apply (proj2 Hmod); lia.
Qed.
Lemma substitution_dot_nonneg__substitution_math : forall p n M X i,
  0 <= i < n -> mat_mod p n (n+1) M -> gauss_success p n M X ->
  0 <= dot_prod M (vector_as_col X) i 0 n.
Proof.
  intros p n M X i Hi [_ HM] [[_ HX] Hsol].
  assert (Hsum : forall k, Z.of_nat k <= n ->
    0 <= dot_prod_nat M (vector_as_col X) i 0 k).
  { induction k; intros Hk; simpl; [lia |].
    pose proof (IHk ltac:(lia)).
    pose proof (HM i (Z.of_nat k) Hi ltac:(lia)).
    pose proof (HX (Z.of_nat k) ltac:(lia)).
    unfold vector_as_col in *. nia. }
  unfold dot_prod. apply Hsum. rewrite Z2Nat.id by lia. lia.
Qed.
