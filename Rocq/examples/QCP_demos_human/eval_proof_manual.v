From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_human Require Import eval_c_program.
#[local] Existing Instance eval_c_program.ProgramCEnv | 0.
From SimpleC.EE.QCP_demos_human Require Import eval_goal.
From SimpleC.EE.QCP_demos_human Require Import eval_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.eval_lib.
Local Open Scope sac.

Require Import SimpleC.EE.QCP_demos_human.eval_proof_manual1.
Require Import SimpleC.EE.QCP_demos_human.eval_proof_manual2.

Include SimpleC.EE.QCP_demos_human.eval_proof_manual1.
Include SimpleC.EE.QCP_demos_human.eval_proof_manual2.
