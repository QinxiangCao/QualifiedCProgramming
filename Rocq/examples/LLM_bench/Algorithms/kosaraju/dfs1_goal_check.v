From SimpleC.EE.LLM_bench.Algorithms.kosaraju Require Import dfs1_goal dfs1_proof_auto dfs1_proof_manual.

Require Import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_h_program_spec_proof.
Module VC_Correctness : VC_Correct.
  Include safeexecE_strategy_proof.
  Include dfs1_proof_auto.
  Include dfs1_proof_manual.
  Include SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_h_program_spec_proof.SpecProof.
End VC_Correctness.
