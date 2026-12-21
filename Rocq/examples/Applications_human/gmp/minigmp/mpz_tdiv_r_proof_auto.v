From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_tdiv_r_c_program.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_tdiv_r_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_tdiv_r_c_program_spec.
Import mpz_tdiv_r_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac_scope.

Lemma proof_of_mpz_tdiv_r_safety_wit_1_r_eq_n : mpz_tdiv_r_safety_wit_1_r_eq_n.
Proof. Admitted.

Lemma proof_of_mpz_tdiv_r_safety_wit_2_r_eq_n : mpz_tdiv_r_safety_wit_2_r_eq_n.
Proof. Admitted.

Lemma proof_of_mpz_tdiv_r_safety_wit_3_r_eq_n_read0 : mpz_tdiv_r_safety_wit_3_r_eq_n_read0.
Proof. Admitted.

Lemma proof_of_mpz_tdiv_r_safety_wit_4_r_eq_n_read0 : mpz_tdiv_r_safety_wit_4_r_eq_n_read0.
Proof. Admitted.

Lemma proof_of_mpz_tdiv_r_entail_wit_4_r_eq_n_read0 : mpz_tdiv_r_entail_wit_4_r_eq_n_read0.
Proof. Admitted.

Lemma proof_of_mpz_tdiv_r_partial_solve_wit_1_r_eq_n : mpz_tdiv_r_partial_solve_wit_1_r_eq_n.
Proof. Admitted.

Lemma proof_of_mpz_tdiv_r_partial_solve_wit_2_r_eq_n_read0 : mpz_tdiv_r_partial_solve_wit_2_r_eq_n_read0.
Proof. Admitted.

