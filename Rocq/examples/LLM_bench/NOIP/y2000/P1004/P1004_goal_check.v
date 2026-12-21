From SimpleC.EE.LLM_bench.NOIP.y2000.P1004 Require Import P1004_goal P1004_proof_auto P1004_proof_manual.

Module VC_Correctness : VC_Correct.
  Include array3_strategy_proof.
  Include array2_strategy_proof.
  Include P1004_proof_auto.
  Include P1004_proof_manual.
End VC_Correctness.
