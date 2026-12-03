From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Algorithms.Prim Require Import prim_adjacency_matrix_return_matrix_goal.
From SimpleC.EE.LLM_bench.Algorithms.Prim Require Import prim_adjacency_matrix_return_matrix_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.graph_matrix_lib.
From SimpleC.Verification Require Import SafeExecPrelude.
Require Import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_lib.
Require Import ListLib.Base.Positional.
Local Open Scope sac.

Require Import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_proof_manual1.
Require Import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_proof_manual2.

Include SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_proof_manual1.
Include SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_proof_manual2.
