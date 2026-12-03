From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Algorithms.kosaraju Require Import kosaraju_rel_goal.
From SimpleC.EE.LLM_bench.Algorithms.kosaraju Require Import kosaraju_rel_proof_auto.
Import naive_C_Rules.
From MonadLib Require Export MonadLib.
From MonadLib.MonadErr Require Export StateRelMonadErr.
From MonadLib.MonadErr Require Import MonadErrHoare.
Export MonadNotation.
Local Open Scope monad.
From AUXLib Require Import relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
Require Import SimpleC.EE.LLM_bench.Algorithms.kosaraju.Kosaraju.
Require Import SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_lib.
Local Open Scope sac.

Require Import SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_proof_manual1.
Require Import SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_proof_manual2.
Require Import SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_proof_manual3.

Include SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_proof_manual1.
Include SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_proof_manual2.
Include SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_proof_manual3.
