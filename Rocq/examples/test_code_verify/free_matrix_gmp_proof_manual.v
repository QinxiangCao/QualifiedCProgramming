From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.test_code_verify Require Import free_matrix_gmp_c_program free_matrix_gmp_goal.
From SimpleC.EE.test_code_verify Require Import free_matrix_gmp_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.test_code_verify.free_matrix_gmp_lib.
Local Open Scope sac.

Lemma proof_of_free_matrix_gmp_entail_wit_1 : free_matrix_gmp_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (Hpos : 0 < rows * cols) by nia.
  assert (Hnonnull : matrix <> 0) by (apply PreH8; lia).
  Exists l.
  unfold mpz_raw_range.
  rewrite indexed_undef_seg_empty.
  split_pure_spatial.
  - change (store_array_rec mpz_store matrix 0 (rows * cols) l) with
      (mpz_array matrix (rows * cols) l).
    cancel.
  - split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_free_matrix_gmp_entail_wit_2 : free_matrix_gmp_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  Exists (sublist 1 (count - i) w).
  split_pure_spatial.
  - cancel (store_array_rec mpz_store matrix (i + 1) count
              (sublist 1 (count - i) w)).
    sep_apply_r_atomic (raw_snoc__array_cleanup matrix i PreH5).
    cancel (mpz_raw_range matrix 0 i).
    set (cell := matrix + i * sizeof(struct "__mpz_struct")).
    change (mpz_raw_header matrix i) with
      (&(cell # struct "__mpz_struct" ->ₛ "_mp_alloc") # Int |->_ **
       &(cell # struct "__mpz_struct" ->ₛ "_mp_size") # Int |->_ **
       &(cell # struct "__mpz_struct" ->ₛ "_mp_d") # Ptr |->_).
    sep_apply_l_atomic (store_int_undef_store_int
      (&(cell # struct "__mpz_struct" ->ₛ "_mp_alloc")) cap).
    sep_apply_l_atomic (store_int_undef_store_int
      (&(cell # struct "__mpz_struct" ->ₛ "_mp_size")) size).
    sep_apply_l_atomic (store_ptr_undef_store_ptr
      (&(cell # struct "__mpz_struct" ->ₛ "_mp_d")) ptr).
    cancel (&(cell # struct "__mpz_struct" ->ₛ "_mp_alloc") # Int |->_).
    cancel.
  - split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_free_matrix_gmp_return_wit_1_split_goal_spatial : free_matrix_gmp_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH1.
  assert (Hnil : mpz_array matrix 0 l |-- “ l = nil ” && emp)
    by exact (store_array_rec_nil Z (mpz_store matrix) 0 l).
  sep_apply_l_atomic Hnil.
  Intros_p Hl. subst l.
  cancel.
Qed.

Lemma proof_of_free_matrix_gmp_return_wit_1 : free_matrix_gmp_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_free_matrix_gmp_return_wit_1_split_goal_spatial.
Qed.

Lemma proof_of_free_matrix_gmp_return_wit_2_split_goal_spatial : free_matrix_gmp_return_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = count) by lia. subst i.
  assert (Hnil : store_array_rec mpz_store matrix count count w |-- “ w = nil ” && emp)
    by exact (store_array_rec_nil Z (mpz_store matrix) count w).
  sep_apply_l_atomic Hnil.
  Intros_p Hw. subst w.
  cancel.
Qed.

Lemma proof_of_free_matrix_gmp_return_wit_2 : free_matrix_gmp_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_free_matrix_gmp_return_wit_2_split_goal_spatial.
Qed.

Lemma proof_of_free_matrix_gmp_which_implies_wit_1_split_goal_spatial : free_matrix_gmp_which_implies_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hlength : store_array_rec mpz_store matrix i count w |-- “ Zlength w = count - i ”)
    by exact (store_array_rec_Zlength Z (mpz_store matrix) i count w).
  prop_apply_p Hlength.
  Intros_p Hlen.
  destruct w as [|h t].
  - rewrite Zlength_nil in Hlen. lia.
  - rewrite Zlength_cons in Hlen.
    rewrite sublist_cons2 by (rewrite ?Zlength_cons; lia).
    replace (1 - 1) with 0 by lia.
    replace (count - i - 1) with (Zlength t) by lia.
    rewrite sublist_self by reflexivity.
    rewrite Znth0_cons.
    change (store_Z (matrix + i * sizeof(struct "__mpz_struct")) h) with (mpz_store matrix i h).
    assert (Hhead : store_array_rec mpz_store matrix i count (h :: t) =
      mpz_store matrix i h ** store_array_rec mpz_store matrix (i + 1) count t)
      by exact (indexed_seg_unfold (mpz_store matrix) i count h t).
    rewrite Hhead. cancel.
Qed.

Lemma proof_of_free_matrix_gmp_which_implies_wit_1 : free_matrix_gmp_which_implies_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_free_matrix_gmp_which_implies_wit_1_split_goal_spatial.
Qed.

