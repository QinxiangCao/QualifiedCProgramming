From SimpleC.EE.LLM_bench.NOIP.y2010.P1190 Require Import water_queue_goal water_queue_proof_auto water_queue_proof_manual.

Module VC_Correctness : VC_Correct.
  Include water_queue_proof_auto.
  Include water_queue_proof_manual.
End VC_Correctness.
