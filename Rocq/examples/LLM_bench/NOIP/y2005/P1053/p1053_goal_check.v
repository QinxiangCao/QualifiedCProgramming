From SimpleC.EE.LLM_bench.NOIP.y2005.P1053 Require Import p1053_goal p1053_proof_auto p1053_proof_manual.

Module VC_Correctness : VC_Correct.
  Include array2_strategy_proof.
  Include p1053_proof_auto.
  Include p1053_proof_manual.
End VC_Correctness.
