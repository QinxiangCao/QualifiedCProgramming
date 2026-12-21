From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.stdlib.glibc Require Import available_c_program.
From SimpleC.EE.stdlib.glibc Require Import available_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
From SimpleC.EE.stdlib.glibc Require Import available_c_program_spec.
Import available_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.stdlib.glibc.two_way_dynamic_lib.
Local Open Scope sac_scope.

Lemma proof_of_available_safety_wit_1 : available_safety_wit_1.
Proof. Admitted.

Lemma proof_of_available_safety_wit_2 : available_safety_wit_2.
Proof. Admitted.

Lemma proof_of_available_return_wit_1 : available_return_wit_1.
Proof. Admitted.

Lemma proof_of_available_return_wit_2 : available_return_wit_2.
Proof. Admitted.

Lemma proof_of_available_return_wit_3 : available_return_wit_3.
Proof. Admitted.

Lemma proof_of_available_partial_solve_wit_1 : available_partial_solve_wit_1.
Proof. Admitted.

