From SimpleC.EE.LLM_bench.NOIP.y2010.P1179 Require Import digit_statistics_goal digit_statistics_proof_auto digit_statistics_proof_manual.

Module VC_Correctness : VC_Correct.
  Include digit_statistics_proof_auto.
  Include digit_statistics_proof_manual.
End VC_Correctness.
