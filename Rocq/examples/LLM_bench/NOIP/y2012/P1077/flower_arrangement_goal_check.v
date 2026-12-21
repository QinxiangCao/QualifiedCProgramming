From SimpleC.EE.LLM_bench.NOIP.y2012.P1077 Require Import flower_arrangement_goal flower_arrangement_proof_auto flower_arrangement_proof_manual.

Module VC_Correctness : VC_Correct.
  Include flower_arrangement_proof_auto.
  Include flower_arrangement_proof_manual.
End VC_Correctness.
