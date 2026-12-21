From SimpleC.EE.LLM_bench.NOIP.y2007.P1099 Require Import P1099_goal P1099_proof_auto P1099_proof_manual.

Module VC_Correctness : VC_Correct.
  Include array2_strategy_proof.
  Include P1099_proof_auto.
  Include P1099_proof_manual.
End VC_Correctness.
