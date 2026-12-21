From SimpleC.EE.LLM_bench.NOIP.y2026.P18117 Require Import bird_goal bird_proof_auto bird_proof_manual.

Module VC_Correctness : VC_Correct.
  Include bird_proof_auto.
  Include bird_proof_manual.
End VC_Correctness.
