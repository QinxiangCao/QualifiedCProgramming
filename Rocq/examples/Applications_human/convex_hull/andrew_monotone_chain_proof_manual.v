From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.convex_hull Require Import andrew_monotone_chain_goal.
From SimpleC.EE.Applications_human.convex_hull Require Import andrew_monotone_chain_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.convex_hull.convex_hull_lib.
Require Import SimpleC.EE.QCP_demos_LLM.sll_merge_rel_lib.
Local Open Scope monad.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
Local Open Scope sac.

Require Import SimpleC.EE.Applications_human.convex_hull.andrew_monotone_chain_proof_manual1.
Require Import SimpleC.EE.Applications_human.convex_hull.andrew_monotone_chain_proof_manual2.
Require Import SimpleC.EE.Applications_human.convex_hull.andrew_monotone_chain_proof_manual3.
Require Import SimpleC.EE.Applications_human.convex_hull.andrew_monotone_chain_proof_manual4.

Include SimpleC.EE.Applications_human.convex_hull.andrew_monotone_chain_proof_manual1.
Include SimpleC.EE.Applications_human.convex_hull.andrew_monotone_chain_proof_manual2.
Include SimpleC.EE.Applications_human.convex_hull.andrew_monotone_chain_proof_manual3.
Include SimpleC.EE.Applications_human.convex_hull.andrew_monotone_chain_proof_manual4.
