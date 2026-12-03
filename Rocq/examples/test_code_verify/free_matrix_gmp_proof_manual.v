From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.test_code_verify Require Import free_matrix_gmp_goal.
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
  unfold mpz_array, MpzArray.full, store_array.
  Exists l.
  unfold mpz_raw_range.
  simpl store_undef_array_rec.
  split_pure_spatial.
  - cancel.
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
    unfold mpz_raw_header, mpz_sizeof.
    sep_apply_l_atomic (store_int_undef_store_int
      (&(((matrix + i * sizeof("__mpz_struct"))) # "__mpz_struct" ->ₛ "_mp_alloc")) cap).
    sep_apply_l_atomic (store_int_undef_store_int
      (&(((matrix + i * sizeof("__mpz_struct"))) # "__mpz_struct" ->ₛ "_mp_size")) size).
    sep_apply_l_atomic (store_ptr_undef_store_ptr
      (&(((matrix + i * sizeof("__mpz_struct"))) # "__mpz_struct" ->ₛ "_mp_d")) ptr).
    cancel.
  - split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_free_matrix_gmp_return_wit_1_split_goal_spatial : free_matrix_gmp_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH1.
  unfold mpz_array, MpzArray.full, store_array.
  sep_apply_l_atomic (store_array_rec_nil Z mpz_store matrix 0 l).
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
  sep_apply_l_atomic (store_array_rec_nil Z mpz_store matrix count w).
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
  prop_apply (store_array_rec_Zlength Z mpz_store matrix i count w).
  Intros_p Hlen.
  destruct w as [|h t].
  - rewrite Zlength_nil in Hlen. lia.
  - rewrite Zlength_cons in Hlen.
    rewrite sublist_cons2 by (rewrite ?Zlength_cons; lia).
    replace (1 - 1) with 0 by lia.
    replace (count - i - 1) with (Zlength t) by lia.
    rewrite sublist_self by reflexivity.
    simpl store_array_rec.
    rewrite Znth0_cons.
    unfold mpz_store, mpz_sizeof.
    cancel.
Qed.

Lemma proof_of_free_matrix_gmp_which_implies_wit_1 : free_matrix_gmp_which_implies_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_free_matrix_gmp_which_implies_wit_1_split_goal_spatial.
Qed.

