From SimpleC.EE.LLM_bench.NOIP.y2003.P1039 Require Import P1039_goal P1039_proof_auto P1039_proof_manual.

Module VC_Correctness : VC_Correct.
  Include array2_strategy_proof.
  Include P1039_proof_auto.
  Include P1039_proof_manual.
End VC_Correctness.
