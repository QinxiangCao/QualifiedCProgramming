From SimpleC.EE.LLM_bench.NOIP.y2008.P1149 Require Import matches_goal matches_proof_auto matches_proof_manual.

Module VC_Correctness : VC_Correct.
  Include matches_proof_auto.
  Include matches_proof_manual.
End VC_Correctness.
