From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.typeinfer Require Import typeinfer_goal.
From SimpleC.EE.Applications_human.typeinfer Require Import typeinfer_lib.
From SimpleC.EE.Applications_human.typeinfer Require Import sound_pv.
Import naive_C_Rules.
Local Open Scope sac.

Require Import SimpleC.EE.Applications_human.typeinfer.typeinfer_proof_manual1.
Require Import SimpleC.EE.Applications_human.typeinfer.typeinfer_proof_manual2.

Include SimpleC.EE.Applications_human.typeinfer.typeinfer_proof_manual1.
Include SimpleC.EE.Applications_human.typeinfer.typeinfer_proof_manual2.
