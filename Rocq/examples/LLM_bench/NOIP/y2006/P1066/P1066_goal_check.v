From SimpleC.EE.LLM_bench.NOIP.y2006.P1066 Require Import P1066_goal P1066_proof_auto P1066_proof_manual.

Module VC_Correctness : VC_Correct.
  Include array2_strategy_proof.
  Include P1066_proof_auto.
  Include P1066_proof_manual.
End VC_Correctness.
