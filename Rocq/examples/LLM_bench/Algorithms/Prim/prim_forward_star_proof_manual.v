From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Algorithms.Prim Require Import prim_forward_star_goal.
From SimpleC.EE.LLM_bench.Algorithms.Prim Require Import prim_forward_star_proof_auto.
Import naive_C_Rules.
From MonadLib Require Export MonadLib.
From MonadLib.StateRelMonad Require Export StateRelMonad.
Export MonadNotation.
Local Open Scope monad.
From AUXLib Require Import relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
Require Import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_lib.
Require Import ListLib.Base.Positional.
Require Import SumLib.ZRange.
Local Open Scope sac.


Require Import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_proof_manual1.
Require Import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_proof_manual2.
Require Import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_proof_manual3.

Include SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_proof_manual1.
Include SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_proof_manual2.
Include SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_proof_manual3.
