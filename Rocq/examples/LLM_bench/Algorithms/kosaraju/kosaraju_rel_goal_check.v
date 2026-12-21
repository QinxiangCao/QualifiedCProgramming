From SimpleC.EE.LLM_bench.Algorithms.kosaraju Require Import kosaraju_rel_goal kosaraju_rel_proof_auto kosaraju_rel_proof_manual.

Require Import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_h_program_spec_proof.
Require Import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_h_program_spec_proof.
Module VC_Correctness : VC_Correct.
  Include safeexecE_strategy_proof.
  Include kosaraju_rel_proof_auto.
  Include kosaraju_rel_proof_manual.
  Include SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_h_program_spec_proof.SpecProof.
  Include SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_h_program_spec_proof.SpecProof.
End VC_Correctness.
