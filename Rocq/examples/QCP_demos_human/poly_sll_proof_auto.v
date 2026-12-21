From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_human Require Import poly_sll_c_program.
From SimpleC.EE.QCP_demos_human Require Import poly_sll_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
From SimpleC.EE.QCP_demos_human Require Import poly_sll_c_program_spec.
Import poly_sll_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.poly_sll_lib.
Local Open Scope sac_scope.

Lemma proof_of_reverse_safety_wit_1 : reverse_safety_wit_1.
Proof. Admitted.

Lemma proof_of_reverse_partial_solve_wit_1 : reverse_partial_solve_wit_1.
Proof. Admitted.

Lemma proof_of_reverse_which_implies_wit_1 : reverse_which_implies_wit_1.
Proof. Admitted.

