From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.stdlib.glibc Require Import strstr_tw_bridge_c_program.
From SimpleC.EE.stdlib.glibc Require Import strstr_tw_bridge_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
From SimpleC.EE.stdlib.glibc Require Import strstr_tw_bridge_c_program_spec.
Import strstr_tw_bridge_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.stdlib.glibc.strstr_tw_bridge_lib.
Local Open Scope sac_scope.

Lemma proof_of_strstr_tw_bridge_return_wit_1 : strstr_tw_bridge_return_wit_1.
Proof. Admitted.

Lemma proof_of_strstr_tw_bridge_partial_solve_wit_1 : strstr_tw_bridge_partial_solve_wit_1.
Proof. Admitted.

