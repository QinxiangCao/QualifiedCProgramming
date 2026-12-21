From SimpleC.EE.LLM_bench.NOIP.y2020.P7114 Require Import stringmatch_goal stringmatch_proof_auto stringmatch_proof_manual.

Module VC_Correctness : VC_Correct.
  Include common_strategy_proof.
  Include int_array_strategy_proof.
  Include char_array_strategy_proof.
  Include stringmatch_proof_auto.
  Include stringmatch_proof_manual.
End VC_Correctness.
