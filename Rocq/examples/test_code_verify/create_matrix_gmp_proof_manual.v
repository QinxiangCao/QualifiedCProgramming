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
From SimpleC.EE.test_code_verify Require Import create_matrix_gmp_goal.
From SimpleC.EE.test_code_verify Require Import create_matrix_gmp_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.test_code_verify.create_matrix_gmp_lib.
Local Open Scope sac.

Lemma proof_of_create_matrix_gmp_entail_wit_1 : create_matrix_gmp_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  rewrite sizeof_mpz_struct, mpz_sizeof_eq_12 in *.
  rewrite unsigned_last_nbits_eq by nia.
  rewrite Z.quot_mul by lia.
  Exists (@nil Z).
  unfold mpz_array, MpzArray.full, store_array.
  cbn [store_array_rec].
  subst.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try rewrite Zlength_nil;
      intros; first [reflexivity | nia].
Qed.

Lemma proof_of_create_matrix_gmp_entail_wit_2 : create_matrix_gmp_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (List.app entries (0 :: nil)).
  split_pure_spatial.
  - unfold mpz_array, MpzArray.full, store_array.
    change (store_Z (matrix + i * sizeof("__mpz_struct")) 0) with
      (mpz_store matrix i 0).
    sep_apply_l_atomic (array_snoc__initialization matrix 0 i entries 0).
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + intros index Hindex.
      destruct (Z_lt_ge_dec index i).
      * rewrite app_Znth1 by lia. apply PreH10. lia.
      * rewrite app_Znth2 by lia.
        replace (index - Zlength entries) with 0 by lia.
        reflexivity.
Qed.

Lemma proof_of_create_matrix_gmp_return_wit_1 : create_matrix_gmp_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i = count) by lia.
  rewrite Hi, PreH2 in *.
  unfold mpz_raw_range.
  rewrite Z.sub_diag. simpl store_undef_array_rec.
  Intros.
  Exists entries.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_create_matrix_gmp_return_wit_2 : create_matrix_gmp_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hprod : row_count * column_count = 0) by nia.
  Exists (@nil Z).
  rewrite Hprod.
  unfold mpz_array, MpzArray.full, store_array.
  simpl store_array_rec.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try reflexivity.
    intros index Hindex. lia.
Qed.

Lemma proof_of_create_matrix_gmp_partial_solve_wit_1_pure_split_goal_1 : create_matrix_gmp_partial_solve_wit_1_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dump_pre_spatial.
  rewrite mpz_sizeof_eq_12. lia.
Qed.

Lemma proof_of_create_matrix_gmp_partial_solve_wit_1_pure_split_goal_2 : create_matrix_gmp_partial_solve_wit_1_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dump_pre_spatial.
  rewrite sizeof_mpz_struct, mpz_sizeof_eq_12 in *.
  rewrite unsigned_last_nbits_eq by nia.
  nia.
Qed.

Lemma proof_of_create_matrix_gmp_partial_solve_wit_1_pure_split_goal_3 : create_matrix_gmp_partial_solve_wit_1_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dump_pre_spatial.
  rewrite sizeof_mpz_struct, mpz_sizeof_eq_12 in *.
  rewrite unsigned_last_nbits_eq by nia.
  subst; assumption.
Qed.

Lemma proof_of_create_matrix_gmp_partial_solve_wit_1_pure_split_goal_4 : create_matrix_gmp_partial_solve_wit_1_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dump_pre_spatial.
  rewrite sizeof_mpz_struct, mpz_sizeof_eq_12 in *.
  rewrite unsigned_last_nbits_eq by nia.
  apply Z.rem_mul. lia.
Qed.

Lemma proof_of_create_matrix_gmp_partial_solve_wit_1_pure : create_matrix_gmp_partial_solve_wit_1_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_create_matrix_gmp_partial_solve_wit_1_pure_split_goal_1.
  - Goal_apply proof_of_create_matrix_gmp_partial_solve_wit_1_pure_split_goal_2.
  - Goal_apply proof_of_create_matrix_gmp_partial_solve_wit_1_pure_split_goal_3.
  - Goal_apply proof_of_create_matrix_gmp_partial_solve_wit_1_pure_split_goal_4.
Qed.

Lemma proof_of_create_matrix_gmp_which_implies_wit_1 : create_matrix_gmp_which_implies_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (raw_head__initialization matrix i count PreH2).
  unfold mpz_raw_header, mpz_sizeof.
  sepcon_assoc_change.
  cancel.
Qed.

