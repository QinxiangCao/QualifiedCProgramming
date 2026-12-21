From SimpleC.EE.LLM_bench.NOIP.y2004.P1092 Require Import P1092_goal P1092_proof_auto P1092_proof_manual.

Module VC_Correctness : VC_Correct.
  Include array2_strategy_proof.
  Include P1092_proof_auto.
  Include P1092_proof_manual.
End VC_Correctness.
