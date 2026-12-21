From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_human.simple_arith Require Import abs_c_program.
From SimpleC.EE.QCP_demos_human.simple_arith Require Import abs_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
From SimpleC.EE.QCP_demos_human.simple_arith Require Import abs_c_program_spec.
Import abs_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Local Open Scope sac_scope.

Lemma proof_of_abs_safety_wit_1 : abs_safety_wit_1.
Proof. Admitted.

Lemma proof_of_abs_safety_wit_2 : abs_safety_wit_2.
Proof. Admitted.

