From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_swap_c_program.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_swap_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_swap_c_program_spec.
Import mpz_swap_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac_scope.

Lemma proof_of_mpz_swap_return_wit_1_plain : mpz_swap_return_wit_1_plain.
Proof. Admitted.

Lemma proof_of_mpz_swap_return_wit_2_u_read0 : mpz_swap_return_wit_2_u_read0.
Proof. Admitted.

Lemma proof_of_mpz_swap_partial_solve_wit_1_plain : mpz_swap_partial_solve_wit_1_plain.
Proof. Admitted.

Lemma proof_of_mpz_swap_partial_solve_wit_2_u_read0 : mpz_swap_partial_solve_wit_2_u_read0.
Proof. Admitted.

Lemma proof_of_mpz_swap_partial_solve_wit_3_plain : mpz_swap_partial_solve_wit_3_plain.
Proof. Admitted.

Lemma proof_of_mpz_swap_partial_solve_wit_4_u_read0 : mpz_swap_partial_solve_wit_4_u_read0.
Proof. Admitted.

Lemma proof_of_mpz_swap_partial_solve_wit_5_plain : mpz_swap_partial_solve_wit_5_plain.
Proof. Admitted.

Lemma proof_of_mpz_swap_partial_solve_wit_6_u_read0 : mpz_swap_partial_solve_wit_6_u_read0.
Proof. Admitted.

