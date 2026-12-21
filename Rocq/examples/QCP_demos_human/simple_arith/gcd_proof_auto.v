From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_human.simple_arith Require Import gcd_c_program.
From SimpleC.EE.QCP_demos_human.simple_arith Require Import gcd_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
From SimpleC.EE.QCP_demos_human.simple_arith Require Import gcd_c_program_spec.
Import gcd_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Local Open Scope sac_scope.

Lemma proof_of_gcd_safety_wit_1 : gcd_safety_wit_1.
Proof. Admitted.

Lemma proof_of_gcd_safety_wit_2 : gcd_safety_wit_2.
Proof. Admitted.

Lemma proof_of_gcd_entail_wit_1 : gcd_entail_wit_1.
Proof. Admitted.

Lemma proof_of_gcd_partial_solve_wit_1 : gcd_partial_solve_wit_1.
Proof. Admitted.

Lemma proof_of_gcd_partial_solve_wit_2 : gcd_partial_solve_wit_2.
Proof. Admitted.

