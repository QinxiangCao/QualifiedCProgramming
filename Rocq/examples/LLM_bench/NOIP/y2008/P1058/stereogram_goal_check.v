From SimpleC.EE.LLM_bench.NOIP.y2008.P1058 Require Import stereogram_goal stereogram_proof_auto stereogram_proof_manual.

Module VC_Correctness : VC_Correct.
  Include array2_strategy_proof.
  Include stereogram_proof_auto.
  Include stereogram_proof_manual.
End VC_Correctness.
