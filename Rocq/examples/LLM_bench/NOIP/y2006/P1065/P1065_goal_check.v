From SimpleC.EE.LLM_bench.NOIP.y2006.P1065 Require Import P1065_goal P1065_proof_auto P1065_proof_manual.

Module VC_Correctness : VC_Correct.
  Include array2_strategy_proof.
  Include P1065_proof_auto.
  Include P1065_proof_manual.
End VC_Correctness.
