From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.gmp.ge Require Import matrix_inverse_gmp_c_program.
From SimpleC.EE.Applications_human.gmp.ge Require Import matrix_inverse_gmp_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
From SimpleC.EE.Applications_human.gmp.ge Require Import matrix_inverse_gmp_c_program_spec.
Import matrix_inverse_gmp_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.Applications_human.gmp.ge.ge_gmp_lib.
Local Open Scope sac_scope.

Lemma proof_of_matrix_inverse_gmp_safety_wit_1 : matrix_inverse_gmp_safety_wit_1.
Proof. Admitted.

Lemma proof_of_matrix_inverse_gmp_safety_wit_2 : matrix_inverse_gmp_safety_wit_2.
Proof. Admitted.

Lemma proof_of_matrix_inverse_gmp_safety_wit_3 : matrix_inverse_gmp_safety_wit_3.
Proof. Admitted.

Lemma proof_of_matrix_inverse_gmp_return_wit_2 : matrix_inverse_gmp_return_wit_2.
Proof. Admitted.

Lemma proof_of_matrix_inverse_gmp_partial_solve_wit_1 : matrix_inverse_gmp_partial_solve_wit_1.
Proof. Admitted.

