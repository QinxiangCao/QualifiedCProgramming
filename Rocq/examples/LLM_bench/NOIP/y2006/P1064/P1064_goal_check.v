From SimpleC.EE.LLM_bench.NOIP.y2006.P1064 Require Import P1064_goal P1064_proof_auto P1064_proof_manual.

Module VC_Correctness : VC_Correct.
  Include array2_strategy_proof.
  Include P1064_proof_auto.
  Include P1064_proof_manual.
End VC_Correctness.
