Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.Applications_human.gmp.ge Require Import build_aug_basis_gmp_goal.
From SimpleC.EE.Applications_human.gmp.ge Require Import build_aug_basis_gmp_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.Applications_human.gmp.ge.ge_gmp_lib.
Local Open Scope sac.

Lemma proof_of_build_aug_basis_gmp_entail_wit_1 : build_aug_basis_gmp_entail_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  prop_apply (mpz_array_Zlength aug (n * (n + 1)) laug).
  Intros_p Hlen.
  Exists laug.
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (mpz_array a (n * n) la).
    cancel (mpz_array aug (n * (n + 1)) laug).
  - repeat split_pures; try solve
      [ dump_pre_spatial; int_auto
      | dump_pre_spatial; nia
      | dump_pre_spatial; apply partial_rep_matrix_0_from_length;
          [unfold matrix_shape; lia | exact Hlen] ].
Qed.

Lemma proof_of_build_aug_basis_gmp_entail_wit_2 : build_aug_basis_gmp_entail_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  Exists laug_cur.
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (mpz_array a (n * n) la).
    cancel (mpz_array aug (n * cols) laug_cur).
  - repeat split_pures; try solve [dump_pre_spatial; int_auto | dump_pre_spatial; nia].
Qed.

Lemma proof_of_build_aug_basis_gmp_entail_wit_3_1 : build_aug_basis_gmp_entail_wit_3_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  set (l_next := replace_Znth idx 1 laug_cur).
  assert (Hpart_next :
    partial_rep_matrix l_next n cols (idx + 1)
      (matrix_aug_basis n A col)).
  { subst l_next.
    eapply (partial_rep_matrix_update_next
      laug_cur n cols idx
      (matrix_aug_basis n A col) i j 1).
    - exact PreH34.
    - lia.
    - lia.
    - unfold row_major_index; lia.
    - unfold matrix_aug_basis, matrix_aug_with_vector, basis_vector.
      subst i j.
      destruct Z.eq_dec; try lia.
      destruct Z.eq_dec; lia. }
  Left. Right.
  Exists l_next.
  subst l_next.
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (mpz_array a (n * n) la).
    cancel (mpz_array aug (n * cols) (replace_Znth idx 1 laug_cur)).
  - split_pures; try exact Hpart_next; try lia;
      dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_build_aug_basis_gmp_entail_wit_3_2 : build_aug_basis_gmp_entail_wit_3_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  set (l_next := replace_Znth idx 1 laug_cur).
  assert (Hpart_next :
    partial_rep_matrix l_next n cols (idx + 1)
      (matrix_aug_basis n A col)).
  { subst l_next.
    eapply (partial_rep_matrix_update_next
      laug_cur n cols idx
      (matrix_aug_basis n A col) i j 1).
    - exact PreH35.
    - split; assumption.
    - split; [assumption | subst j; rewrite PreH8; lia].
    - unfold row_major_index; exact PreH23.
    - unfold matrix_aug_basis, matrix_aug_with_vector, basis_vector.
      subst i j.
      destruct (Z.eq_dec n n) as [_ | Hneq]; [| contradiction].
      destruct (Z.eq_dec col col) as [_ | Hneq]; [reflexivity | contradiction]. }
  Left. Right.
  Exists l_next.
  subst l_next.
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (mpz_array a (n * n) la).
    cancel (mpz_array aug (n * cols) (replace_Znth idx 1 laug_cur)).
  - split_pures; try exact Hpart_next; try lia;
      dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_build_aug_basis_gmp_entail_wit_3_3 : build_aug_basis_gmp_entail_wit_3_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  set (l_next := replace_Znth idx 0 laug_cur).
  assert (Hpart_next :
    partial_rep_matrix l_next n cols (idx + 1)
      (matrix_aug_basis n A col)).
  { subst l_next.
    eapply (partial_rep_matrix_update_next
      laug_cur n cols idx
      (matrix_aug_basis n A col) i j 0).
    - exact PreH34.
    - split; assumption.
    - split; [assumption | subst j; rewrite PreH8; lia].
    - unfold row_major_index; exact PreH23.
    - unfold matrix_aug_basis, matrix_aug_with_vector, basis_vector.
      subst j.
      destruct (Z.eq_dec n n) as [_ | Hneq]; [| contradiction].
      destruct (Z.eq_dec i col) as [Heq | Hneq]; [contradiction | reflexivity]. }
  Left. Right.
  Exists l_next.
  subst l_next.
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (mpz_array a (n * n) la).
    cancel (mpz_array aug (n * cols) (replace_Znth idx 0 laug_cur)).
  - split_pures; try exact Hpart_next; try lia;
      dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_build_aug_basis_gmp_entail_wit_3_4 : build_aug_basis_gmp_entail_wit_3_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  Left. Right.
  set (l_next := replace_Znth idx 0 laug_cur).
  assert (Hpart_next :
    partial_rep_matrix l_next n cols (idx + 1)
      (matrix_aug_basis n A col)).
  { subst l_next.
    eapply (partial_rep_matrix_update_next
      laug_cur n cols idx
      (matrix_aug_basis n A col) i j 0).
    - exact PreH35.
    - split; assumption.
    - split; [assumption | subst j; rewrite PreH8; lia].
    - unfold row_major_index; exact PreH23.
    - unfold matrix_aug_basis, matrix_aug_with_vector, basis_vector.
      subst j.
      destruct (Z.eq_dec n n) as [_ | Hneq]; [| contradiction].
      destruct (Z.eq_dec i col) as [Heq | Hneq]; [contradiction | reflexivity]. }
  Exists l_next.
  subst l_next.
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (mpz_array a (n * n) la).
    cancel (mpz_array aug (n * cols) (replace_Znth idx 0 laug_cur)).
  - split_pures; try exact Hpart_next; try lia;
      dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_build_aug_basis_gmp_entail_wit_3_5 : build_aug_basis_gmp_entail_wit_3_5.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  set (v := Znth (i * n + j) la 0).
  assert (Hj_lt_n : j < n) by lia.
  assert (Hval : v = matrix_aug_basis n A col i j).
  { subst v.
    replace (i * n + j) with (row_major_index n i j)
      by (unfold row_major_index; lia).
    rewrite (rep_matrix_nth la n n
      A i j PreH32); try lia.
    unfold matrix_aug_basis, matrix_aug_with_vector.
    destruct (Z.eq_dec j n) as [Heq | Hneq]; [contradiction | reflexivity]. }
  set (l_next := replace_Znth idx v laug_cur).
  assert (Hpart_next :
    partial_rep_matrix l_next n cols (idx + 1)
      (matrix_aug_basis n A col)).
  { subst l_next.
    eapply (partial_rep_matrix_update_next
      laug_cur n cols idx
      (matrix_aug_basis n A col) i j v).
    - exact PreH34.
    - split; assumption.
    - split; assumption.
    - unfold row_major_index; exact PreH22.
    - exact Hval. }
  subst v.
  destruct (Z_lt_dec (j + 1) n) as [Hj_next_lt | Hj_next_ge].
  - Right.
    assert (Hsrc_next_bounds : 0 <= i * n + (j + 1) < n * n).
    { split.
      - lia.
      - assert (Hle : (i + 1) * n <= n * n).
        { apply Z.mul_le_mono_nonneg_r; lia. }
        replace ((i + 1) * n) with (i * n + n) in Hle by ring.
        assert (i * n + (j + 1) < i * n + n) by lia.
        lia. }
    Exists l_next.
    subst l_next.
    split_pure_spatial.
    + cancel (mpz_array aug (n * cols)
        (replace_Znth idx (Znth (i * n + j) la 0) laug_cur)).
      cancel (mpz_array a (n * n) la).
      cancel (store_Z p zp).
    + split_pures; try exact Hpart_next; try lia;
        dump_pre_spatial; try assumption; try lia.
  - Left.
    Exists l_next.
    subst l_next.
    split_pure_spatial.
    + cancel (mpz_array aug (n * cols)
        (replace_Znth idx (Znth (i * n + j) la 0) laug_cur)).
      cancel (mpz_array a (n * n) la).
      cancel (store_Z p zp).
    + split_pures; try exact Hpart_next; try lia;
        dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_build_aug_basis_gmp_entail_wit_4_1 : build_aug_basis_gmp_entail_wit_4_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (Hj_cols : j = cols) by lia.
  assert (Hidx_next : idx = (i + 1) * cols).
  { rewrite PreH21. rewrite Hj_cols. ring. }
  Exists laug_cur.
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (mpz_array a (n * n) la).
    cancel (mpz_array aug (n * cols) laug_cur).
  - split_pures; try exact PreH32; try lia;
      dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_build_aug_basis_gmp_entail_wit_4_2 : build_aug_basis_gmp_entail_wit_4_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (Hj_cols : j = cols) by lia.
  assert (Hidx_next : idx = (i + 1) * cols).
  { rewrite PreH21. rewrite Hj_cols. ring. }
  Exists laug_cur.
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (mpz_array a (n * n) la).
    cancel (mpz_array aug (n * cols) laug_cur).
  - split_pures; try exact PreH33; try lia;
      dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_build_aug_basis_gmp_entail_wit_4_3 : build_aug_basis_gmp_entail_wit_4_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (Hj_cols : j = cols) by lia.
  assert (Hidx_next : idx = (i + 1) * cols).
  { rewrite PreH21. rewrite Hj_cols. ring. }
  Exists laug_cur.
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (mpz_array a (n * n) la).
    cancel (mpz_array aug (n * cols) laug_cur).
  - split_pures; try exact PreH32; try lia;
      dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_build_aug_basis_gmp_entail_wit_4_4 : build_aug_basis_gmp_entail_wit_4_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (Hj_cols : j = cols) by lia.
  assert (Hidx_next : idx = (i + 1) * cols).
  { rewrite PreH21. rewrite Hj_cols. ring. }
  Exists laug_cur.
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (mpz_array a (n * n) la).
    cancel (mpz_array aug (n * cols) laug_cur).
  - split_pures; try exact PreH33; try lia;
      dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_build_aug_basis_gmp_return_wit_1 : build_aug_basis_gmp_return_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (Hi_done : i = n) by lia.
  assert (Hidx_full : idx = n * cols).
  { rewrite PreH19. rewrite Hi_done. ring. }
  Exists laug_cur.
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (mpz_array a (n * n) la).
    replace (n * (n + 1)) with (n * cols) by lia.
    cancel (mpz_array aug (n * cols) laug_cur).
  - split_pures.
    + dump_pre_spatial.
      replace (n + 1) with cols by lia.
      apply partial_full_implies_rep_matrix.
      rewrite <- Hidx_full.
      exact PreH26.
    + dump_pre_spatial.
      apply matrix_aug_basis_mat_mod; assumption.
Qed.
