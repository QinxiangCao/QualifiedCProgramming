From SimpleC.EE.LLM_bench.NOIP.y2009.P1074 Require Import p1074_goal p1074_proof_auto p1074_proof_manual.

Module VC_Correctness : VC_Correct.
  Include array2_strategy_proof.
  Include p1074_proof_auto.
  Include p1074_proof_manual.
End VC_Correctness.
