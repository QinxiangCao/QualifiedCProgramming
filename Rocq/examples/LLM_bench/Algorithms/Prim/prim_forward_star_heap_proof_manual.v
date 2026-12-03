From SimpleC.Verification Require Import VCPrelude.
From SimpleC.SL Require Import IntLib.
From SimpleC.EE.LLM_bench.Algorithms.Prim Require Import prim_forward_star_heap_goal.
From SimpleC.EE.LLM_bench.Algorithms.Prim Require Import prim_forward_star_heap_proof_auto.
Import naive_C_Rules.
From MonadLib Require Export MonadLib.
From MonadLib.StateRelMonad Require Export StateRelMonad.
Export MonadNotation.
Local Open Scope monad.
From AUXLib Require Import relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
Require Import GraphLib.graph_basic.
Require Import SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_lib.
Require Import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_lib.
From ListLib.Base Require Import Positional.
Local Open Scope sac.


Require Import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_proof_manual1.
Require Import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_proof_manual2.

Include SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_proof_manual1.
Include SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_proof_manual2.
