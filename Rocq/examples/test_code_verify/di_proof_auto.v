From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.test_code_verify Require Import di_goal.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.test_code_verify.di_lib.
Local Open Scope sac.

Lemma proof_of_check_mpz_div_identity_safety_wit_1 : check_mpz_div_identity_safety_wit_1.
Proof. pre_process_default. Qed.

Lemma proof_of_check_mpz_div_identity_safety_wit_2 : check_mpz_div_identity_safety_wit_2.
Proof. pre_process_default. Qed.

Lemma proof_of_check_mpz_div_identity_safety_wit_3 : check_mpz_div_identity_safety_wit_3.
Proof. pre_process_default. Qed.

Lemma proof_of_check_mpz_div_identity_safety_wit_4 : check_mpz_div_identity_safety_wit_4.
Proof. pre_process_default. Qed.

Lemma proof_of_check_mpz_div_identity_safety_wit_5 : check_mpz_div_identity_safety_wit_5.
Proof. pre_process_default. Qed.

Lemma proof_of_check_mpz_div_identity_safety_wit_6 : check_mpz_div_identity_safety_wit_6.
Proof. pre_process_default. Qed.

Lemma proof_of_check_mpz_div_identity_partial_solve_wit_1 : check_mpz_div_identity_partial_solve_wit_1.
Proof. pre_process_default. Qed.

Lemma proof_of_check_mpz_div_identity_partial_solve_wit_2 : check_mpz_div_identity_partial_solve_wit_2.
Proof. pre_process_default. Qed.

Lemma proof_of_check_mpz_div_identity_partial_solve_wit_3 : check_mpz_div_identity_partial_solve_wit_3.
Proof. pre_process_default. Qed.

Lemma proof_of_check_mpz_div_identity_partial_solve_wit_4_pure : check_mpz_div_identity_partial_solve_wit_4_pure.
Proof. pre_process_default. Qed.

Lemma proof_of_check_mpz_div_identity_partial_solve_wit_4 : check_mpz_div_identity_partial_solve_wit_4.
Proof. unfold check_mpz_div_identity_partial_solve_wit_4, check_mpz_div_identity_partial_solve_wit_4_aux. intros. entailer_with ltac:(auto || lia). Qed.

Lemma proof_of_check_mpz_div_identity_partial_solve_wit_5 : check_mpz_div_identity_partial_solve_wit_5.
Proof. pre_process_default. Qed.

Lemma proof_of_check_mpz_div_identity_partial_solve_wit_6 : check_mpz_div_identity_partial_solve_wit_6.
Proof. pre_process_default. Qed.

Lemma proof_of_check_mpz_div_identity_partial_solve_wit_7 : check_mpz_div_identity_partial_solve_wit_7.
Proof. pre_process_default. Qed.

Lemma proof_of_check_mpz_div_identity_partial_solve_wit_8 : check_mpz_div_identity_partial_solve_wit_8.
Proof. pre_process_default. Qed.

Lemma proof_of_check_mpz_div_identity_partial_solve_wit_9 : check_mpz_div_identity_partial_solve_wit_9.
Proof. pre_process_default. Qed.

Lemma proof_of_check_mpz_div_identity_partial_solve_wit_10 : check_mpz_div_identity_partial_solve_wit_10.
Proof. pre_process_default. Qed.

Lemma proof_of_check_mpz_div_identity_partial_solve_wit_11 : check_mpz_div_identity_partial_solve_wit_11.
Proof. pre_process_default. Qed.

Lemma proof_of_test_mpz_div_identity_safety_wit_1 : test_mpz_div_identity_safety_wit_1.
Proof. pre_process_default. Qed.

Lemma proof_of_test_mpz_div_identity_safety_wit_2 : test_mpz_div_identity_safety_wit_2.
Proof. pre_process_default. Qed.

Lemma proof_of_test_mpz_div_identity_partial_solve_wit_1 : test_mpz_div_identity_partial_solve_wit_1.
Proof. pre_process_default. Qed.

Lemma proof_of_test_mpz_div_identity_partial_solve_wit_2 : test_mpz_div_identity_partial_solve_wit_2.
Proof. pre_process_default. Qed.

Lemma proof_of_test_mpz_div_identity_partial_solve_wit_3 : test_mpz_div_identity_partial_solve_wit_3.
Proof. pre_process_default. Qed.

Lemma proof_of_test_mpz_div_identity_partial_solve_wit_4 : test_mpz_div_identity_partial_solve_wit_4.
Proof. pre_process_default. Qed.

Lemma proof_of_test_mpz_div_identity_partial_solve_wit_5 : test_mpz_div_identity_partial_solve_wit_5.
Proof. pre_process_default. Qed.

Lemma proof_of_test_mpz_div_identity_partial_solve_wit_6_pure : test_mpz_div_identity_partial_solve_wit_6_pure.
Proof. pre_process_default. Qed.

Lemma proof_of_test_mpz_div_identity_partial_solve_wit_6 : test_mpz_div_identity_partial_solve_wit_6.
Proof. unfold test_mpz_div_identity_partial_solve_wit_6, test_mpz_div_identity_partial_solve_wit_6_aux. intros. sep_apply (store_Z_to_optional_store_Z_nonzero retval 0 PreH2). entailer_with ltac:(auto). Qed.

Lemma proof_of_test_mpz_div_identity_partial_solve_wit_7 : test_mpz_div_identity_partial_solve_wit_7.
Proof. unfold test_mpz_div_identity_partial_solve_wit_7. intros. sep_apply (optional_store_Z_nonzero retval qv PreH6). entailer_with ltac:(auto). Qed.

Lemma proof_of_test_mpz_div_identity_partial_solve_wit_8_pure : test_mpz_div_identity_partial_solve_wit_8_pure.
Proof. pre_process_default. Qed.

Lemma proof_of_test_mpz_div_identity_partial_solve_wit_8 : test_mpz_div_identity_partial_solve_wit_8.
Proof. unfold test_mpz_div_identity_partial_solve_wit_8, test_mpz_div_identity_partial_solve_wit_8_aux. intros. entailer_with ltac:(auto || lia). Qed.

Lemma proof_of_test_mpz_div_identity_partial_solve_wit_9 : test_mpz_div_identity_partial_solve_wit_9.
Proof. unfold test_mpz_div_identity_partial_solve_wit_9. intros. subst A rv_2. entailer!. Qed.

Lemma proof_of_test_mpz_div_identity_partial_solve_wit_10 : test_mpz_div_identity_partial_solve_wit_10.
Proof. unfold test_mpz_div_identity_partial_solve_wit_10. intros. subst A. entailer!. Qed.

Lemma proof_of_test_mpz_div_identity_partial_solve_wit_11 : test_mpz_div_identity_partial_solve_wit_11.
Proof. pre_process_default. Qed.

Lemma proof_of_test_mpz_div_identity_partial_solve_wit_12 : test_mpz_div_identity_partial_solve_wit_12.
Proof. pre_process_default. Qed.

Lemma proof_of_test_mpz_div_identity_partial_solve_wit_13 : test_mpz_div_identity_partial_solve_wit_13.
Proof. pre_process_default. Qed.

Lemma proof_of_test_mpz_div_identity_partial_solve_wit_14 : test_mpz_div_identity_partial_solve_wit_14.
Proof. pre_process_default. Qed.

Lemma proof_of_test_mpz_div_identity_partial_solve_wit_15 : test_mpz_div_identity_partial_solve_wit_15.
Proof. pre_process_default. Qed.

Lemma proof_of_test_mpz_div_identity_partial_solve_wit_16 : test_mpz_div_identity_partial_solve_wit_16.
Proof. pre_process_default. Qed.

Lemma proof_of_test_mpz_div_identity_partial_solve_wit_17 : test_mpz_div_identity_partial_solve_wit_17.
Proof. pre_process_default. Qed.

Lemma proof_of_test_mpz_div_identity_partial_solve_wit_18 : test_mpz_div_identity_partial_solve_wit_18.
Proof. pre_process_default. Qed.
