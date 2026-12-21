From SimpleC.EE.LLM_bench.NOIP.y2000.P1018 Require Import P1018_goal P1018_proof_auto P1018_proof_manual.

Module VC_Correctness : VC_Correct.
  Include array3_strategy_proof.
  Include array2_strategy_proof.
  Include P1018_proof_auto.
  Include P1018_proof_manual.
End VC_Correctness.
