From SimpleC.EE.LLM_bench.Algorithms.kosaraju Require Import dfs2_goal dfs2_proof_auto dfs2_proof_manual.

Require Import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_h_program_spec_proof.
Module VC_Correctness : VC_Correct.
  Include safeexecE_strategy_proof.
  Include dfs2_proof_auto.
  Include dfs2_proof_manual.
  Include SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_h_program_spec_proof.SpecProof.
End VC_Correctness.
