From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.LiteOS Require Import OsDeleteNodeSortLink_c_program.
From SimpleC.EE.Applications_human.LiteOS Require Import OsDeleteNodeSortLink_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
From SimpleC.EE.Applications_human.LiteOS Require Import OsDeleteNodeSortLink_c_program_spec.
Import OsDeleteNodeSortLink_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.glob_vars_and_defs.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.Los_Verify_State_def.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.sortlink.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.dll.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.tick_backup.
Local Open Scope sac_scope.

Lemma proof_of_OsDeleteNodeSortLink_safety_wit_1 : OsDeleteNodeSortLink_safety_wit_1.
Proof. Admitted.

Lemma proof_of_OsDeleteNodeSortLink_safety_wit_2 : OsDeleteNodeSortLink_safety_wit_2.
Proof. Admitted.

Lemma proof_of_OsDeleteNodeSortLink_partial_solve_wit_1 : OsDeleteNodeSortLink_partial_solve_wit_1.
Proof. Admitted.

Lemma proof_of_OsDeleteNodeSortLink_partial_solve_wit_2 : OsDeleteNodeSortLink_partial_solve_wit_2.
Proof. Admitted.

Lemma proof_of_OsDeleteNodeSortLink_partial_solve_wit_3 : OsDeleteNodeSortLink_partial_solve_wit_3.
Proof. Admitted.

