From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_human Require Import chars_c_program.
From SimpleC.EE.QCP_demos_human Require Import chars_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
From SimpleC.EE.QCP_demos_human Require Import chars_c_program_spec.
Import chars_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Local Open Scope sac_scope.

Lemma proof_of_chars_initialize_safety_wit_1 : chars_initialize_safety_wit_1.
Proof. Admitted.

Lemma proof_of_chars_initialize_safety_wit_2 : chars_initialize_safety_wit_2.
Proof. Admitted.

Lemma proof_of_chars_initialize_safety_wit_3 : chars_initialize_safety_wit_3.
Proof. Admitted.

Lemma proof_of_chars_initialize_partial_solve_wit_1 : chars_initialize_partial_solve_wit_1.
Proof. Admitted.

