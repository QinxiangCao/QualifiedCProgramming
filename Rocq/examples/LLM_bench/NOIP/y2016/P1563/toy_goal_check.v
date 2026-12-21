From SimpleC.EE.LLM_bench.NOIP.y2016.P1563 Require Import toy_goal toy_proof_auto toy_proof_manual.

Module VC_Correctness : VC_Correct.
  Include toy_proof_auto.
  Include toy_proof_manual.
End VC_Correctness.
