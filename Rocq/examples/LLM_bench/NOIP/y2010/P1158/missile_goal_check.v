From SimpleC.EE.LLM_bench.NOIP.y2010.P1158 Require Import missile_goal missile_proof_auto missile_proof_manual.

Module VC_Correctness : VC_Correct.
  Include missile_proof_auto.
  Include missile_proof_manual.
End VC_Correctness.
