From SimpleC.EE.LLM_bench.NOIP.y2010.P1514 Require Import water_city_goal water_city_proof_auto water_city_proof_manual.

Module VC_Correctness : VC_Correct.
  Include water_city_proof_auto.
  Include water_city_proof_manual.
End VC_Correctness.
