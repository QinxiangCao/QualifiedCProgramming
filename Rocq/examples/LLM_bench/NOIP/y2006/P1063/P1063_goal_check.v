From SimpleC.EE.LLM_bench.NOIP.y2006.P1063 Require Import P1063_goal P1063_proof_auto P1063_proof_manual.

Module VC_Correctness : VC_Correct.
  Include array2_strategy_proof.
  Include P1063_proof_auto.
  Include P1063_proof_manual.
End VC_Correctness.
