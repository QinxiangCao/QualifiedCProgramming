From SimpleC.EE.LLM_bench.NOIP.y2005.P1051 Require Import p1051_goal p1051_proof_auto p1051_proof_manual.

Module VC_Correctness : VC_Correct.
  Include array2_strategy_proof.
  Include p1051_proof_auto.
  Include p1051_proof_manual.
End VC_Correctness.
