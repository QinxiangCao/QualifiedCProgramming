From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_LLM Require Import bst_insert_rec_c_program.
From SimpleC.EE.QCP_demos_LLM Require Import bst_insert_rec_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
From SimpleC.EE.QCP_demos_LLM Require Import bst_insert_rec_c_program_spec.
Import bst_insert_rec_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.bst_lib.
Import get_right_most.
Local Open Scope sac_scope.

Lemma proof_of_insert_safety_wit_1 : insert_safety_wit_1.
Proof. Admitted.

Lemma proof_of_insert_safety_wit_2 : insert_safety_wit_2.
Proof. Admitted.

Lemma proof_of_insert_safety_wit_3 : insert_safety_wit_3.
Proof. Admitted.

Lemma proof_of_insert_partial_solve_wit_1 : insert_partial_solve_wit_1.
Proof. Admitted.

Lemma proof_of_insert_partial_solve_wit_2_pure : insert_partial_solve_wit_2_pure.
Proof. Admitted.

Lemma proof_of_insert_partial_solve_wit_2 : insert_partial_solve_wit_2.
Proof. Admitted.

Lemma proof_of_insert_partial_solve_wit_3_pure : insert_partial_solve_wit_3_pure.
Proof. Admitted.

Lemma proof_of_insert_partial_solve_wit_3 : insert_partial_solve_wit_3.
Proof. Admitted.

