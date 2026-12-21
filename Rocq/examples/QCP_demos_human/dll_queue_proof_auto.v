From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_human Require Import dll_queue_c_program.
From SimpleC.EE.QCP_demos_human Require Import dll_queue_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
From SimpleC.EE.QCP_demos_human Require Import dll_queue_c_program_spec.
Import dll_queue_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.dll_queue_lib.
Local Open Scope sac_scope.

Lemma proof_of_enqueue_safety_wit_1 : enqueue_safety_wit_1.
Proof. Admitted.

Lemma proof_of_enqueue_safety_wit_2 : enqueue_safety_wit_2.
Proof. Admitted.

Lemma proof_of_enqueue_safety_wit_3 : enqueue_safety_wit_3.
Proof. Admitted.

Lemma proof_of_enqueue_safety_wit_4 : enqueue_safety_wit_4.
Proof. Admitted.

Lemma proof_of_enqueue_partial_solve_wit_1 : enqueue_partial_solve_wit_1.
Proof. Admitted.

Lemma proof_of_enqueue_partial_solve_wit_2 : enqueue_partial_solve_wit_2.
Proof. Admitted.

Lemma proof_of_enqueue_partial_solve_wit_3 : enqueue_partial_solve_wit_3.
Proof. Admitted.

Lemma proof_of_dequeue_safety_wit_1 : dequeue_safety_wit_1.
Proof. Admitted.

Lemma proof_of_dequeue_safety_wit_2 : dequeue_safety_wit_2.
Proof. Admitted.

Lemma proof_of_dequeue_safety_wit_3 : dequeue_safety_wit_3.
Proof. Admitted.

Lemma proof_of_dequeue_partial_solve_wit_1 : dequeue_partial_solve_wit_1.
Proof. Admitted.

Lemma proof_of_dequeue_partial_solve_wit_2 : dequeue_partial_solve_wit_2.
Proof. Admitted.

Lemma proof_of_dequeue_partial_solve_wit_3 : dequeue_partial_solve_wit_3.
Proof. Admitted.

