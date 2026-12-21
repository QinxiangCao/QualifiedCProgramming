From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_tutorial Require Import swap_simple5_c_program.
From SimpleC.EE.QCP_demos_tutorial Require Import swap_simple5_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
From SimpleC.EE.QCP_demos_tutorial Require Import swap_simple5_c_program_spec.
Import swap_simple5_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_tutorial.int_pair_additional_lib.
Local Open Scope sac_scope.

Lemma proof_of_swap_int_pair_entail_wit_1 : swap_int_pair_entail_wit_1.
Proof. Admitted.

Lemma proof_of_swap_int_pair_entail_wit_2 : swap_int_pair_entail_wit_2.
Proof. Admitted.

Lemma proof_of_swap_int_pair_return_wit_1 : swap_int_pair_return_wit_1.
Proof. Admitted.

Lemma proof_of_swap_int_pair2_return_wit_1 : swap_int_pair2_return_wit_1.
Proof. Admitted.

Lemma proof_of_swap_int_pair2_partial_solve_wit_1 : swap_int_pair2_partial_solve_wit_1.
Proof. Admitted.

Lemma proof_of_swap_int_pair2_partial_solve_wit_2 : swap_int_pair2_partial_solve_wit_2.
Proof. Admitted.

Lemma proof_of_swap_int_pair2_partial_solve_wit_3 : swap_int_pair2_partial_solve_wit_3.
Proof. Admitted.

Lemma proof_of_swap_int_pair2_partial_solve_wit_4 : swap_int_pair2_partial_solve_wit_4.
Proof. Admitted.

