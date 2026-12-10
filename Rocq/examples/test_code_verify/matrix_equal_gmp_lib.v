From Stdlib Require Import ZArith List.
Import ListNotations.
Local Open Scope Z_scope.
Require Export SimpleC.EE.Applications_human.gmp.ge.ge_gmp_lib.


From Stdlib Require Import Lia.
Lemma flat_mismatch_not_matrix_eq__matrix_results :
  forall la lb rows cols A B k,
    rep_matrix la rows cols A ->
    rep_matrix lb rows cols B ->
    0 <= k < rows * cols ->
    ListLib.Base.Positional.Znth k la 0 <>
    ListLib.Base.Positional.Znth k lb 0 ->
    ~ matrix_eq_on rows cols A B.
Proof.
  intros la lb rows cols A B k HA HB Hk Hneq Heq.
  pose proof (rep_matrix_shape la rows cols A HA) as Hshape.
  unfold matrix_shape in Hshape.
  assert (Hcols : 0 < cols) by nia.
  pose proof (Z.div_mod k cols ltac:(lia)) as Hdiv.
  pose proof (Z.mod_pos_bound k cols Hcols) as Hmod.
  assert (Hr : 0 <= k / cols < rows).
  { split.
    - apply Z.div_pos; lia.
    - apply Z.div_lt_upper_bound; lia. }
  assert (Hindex : row_major_index cols (k / cols) (k mod cols) = k).
  { unfold row_major_index. nia. }
  pose proof (rep_matrix_nth la rows cols A _ _ HA Hr Hmod) as HAn.
  pose proof (rep_matrix_nth lb rows cols B _ _ HB Hr Hmod) as HBn.
  rewrite Hindex in HAn, HBn.
  apply Hneq. rewrite HAn, HBn. apply Heq; assumption.
Qed.
