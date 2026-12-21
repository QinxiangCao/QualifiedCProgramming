From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_human Require Import swap_c_program.
From SimpleC.EE.QCP_demos_human Require Import swap_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
From SimpleC.EE.QCP_demos_human Require Import swap_c_program_spec.
Import swap_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Local Open Scope sac_scope.

Lemma proof_of_swap_return_wit_1_eq : swap_return_wit_1_eq.
Proof. Admitted.

Lemma proof_of_swap_return_wit_2_neq : swap_return_wit_2_neq.
Proof. Admitted.

Lemma proof_of_swap_partial_solve_wit_1_eq : swap_partial_solve_wit_1_eq.
Proof. Admitted.

Lemma proof_of_swap_partial_solve_wit_2_eq : swap_partial_solve_wit_2_eq.
Proof. Admitted.

Lemma proof_of_swap_partial_solve_wit_3_eq : swap_partial_solve_wit_3_eq.
Proof. Admitted.

Lemma proof_of_swap_test1_return_wit_1 : swap_test1_return_wit_1.
Proof. Admitted.

Lemma proof_of_swap_test1_partial_solve_wit_1 : swap_test1_partial_solve_wit_1.
Proof. Admitted.

Lemma proof_of_swap_test2_return_wit_1 : swap_test2_return_wit_1.
Proof. Admitted.

Lemma proof_of_swap_test2_partial_solve_wit_1 : swap_test2_partial_solve_wit_1.
Proof. Admitted.

