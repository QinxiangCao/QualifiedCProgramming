From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_human Require Import sll_insert_sort_c_program.
From SimpleC.EE.QCP_demos_human Require Import sll_insert_sort_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
From SimpleC.EE.QCP_demos_human Require Import sll_insert_sort_c_program_spec.
Import sll_insert_sort_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.sll_lib.
Require Import SimpleC.EE.QCP_demos_human.sll_insert_sort_lib.
Local Open Scope sac_scope.

Lemma proof_of_insertion_safety_wit_1 : insertion_safety_wit_1.
Proof. Admitted.

Lemma proof_of_insertion_partial_solve_wit_1 : insertion_partial_solve_wit_1.
Proof. Admitted.

Lemma proof_of_insertion_partial_solve_wit_2 : insertion_partial_solve_wit_2.
Proof. Admitted.

Lemma proof_of_insertion_partial_solve_wit_3 : insertion_partial_solve_wit_3.
Proof. Admitted.

Lemma proof_of_insertion_partial_solve_wit_4 : insertion_partial_solve_wit_4.
Proof. Admitted.

Lemma proof_of_insertion_which_implies_wit_1 : insertion_which_implies_wit_1.
Proof. Admitted.

Lemma proof_of_insertion_sort_safety_wit_1 : insertion_sort_safety_wit_1.
Proof. Admitted.

Lemma proof_of_insertion_sort_safety_wit_2 : insertion_sort_safety_wit_2.
Proof. Admitted.

Lemma proof_of_insertion_sort_partial_solve_wit_1 : insertion_sort_partial_solve_wit_1.
Proof. Admitted.

Lemma proof_of_insertion_sort_partial_solve_wit_2 : insertion_sort_partial_solve_wit_2.
Proof. Admitted.

Lemma proof_of_insertion_sort_which_implies_wit_1 : insertion_sort_which_implies_wit_1.
Proof. Admitted.

