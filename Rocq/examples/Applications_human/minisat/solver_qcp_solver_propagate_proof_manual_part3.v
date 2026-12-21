From SimpleC.EE.Applications_human.minisat Require Import solver_qcp_solver_propagate_c_program.
From SimpleC.Verification Require Import VCPrelude.
From Stdlib Require Import Reals.
Local Open Scope R_scope.
Local Open Scope Z_scope.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.minisat.solver_qcp_lib.
Local Open Scope sac.


Require Export SimpleC.EE.Applications_human.minisat.solver_qcp_proof_common.

Require Import SimpleC.EE.Applications_human.minisat.solver_qcp_solver_propagate_goal.
Require Import SimpleC.EE.Applications_human.minisat.solver_qcp_proof_automation.

From SimpleC.EE.Applications_human.minisat Require Import
  solver_qcp_solver_propagate_proof_manual_part3_pure
  solver_qcp_solver_propagate_proof_manual_part3_entail.

Include solver_qcp_solver_propagate_proof_manual_part3_pure.
Include solver_qcp_solver_propagate_proof_manual_part3_entail.
