From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_abs_c_program.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_abs_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_abs_c_program_spec.
Import mpz_abs_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac_scope.

Lemma proof_of_mpz_abs_entail_wit_2_neq : mpz_abs_entail_wit_2_neq.
Proof. Admitted.

Lemma proof_of_mpz_abs_partial_solve_wit_1_eq : mpz_abs_partial_solve_wit_1_eq.
Proof. Admitted.

Lemma proof_of_mpz_abs_partial_solve_wit_2_neq : mpz_abs_partial_solve_wit_2_neq.
Proof. Admitted.

Lemma proof_of_mpz_abs_partial_solve_wit_3_eq : mpz_abs_partial_solve_wit_3_eq.
Proof. Admitted.

Lemma proof_of_mpz_abs_partial_solve_wit_4_neq : mpz_abs_partial_solve_wit_4_neq.
Proof. Admitted.

