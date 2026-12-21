From SimpleC.EE.LLM_bench.NOIP.y2022.P8865 Require Import plant_goal plant_proof_auto plant_proof_manual.

Module VC_Correctness : VC_Correct.
  Include array2_strategy_proof.
  Include plant_proof_auto.
  Include plant_proof_manual.
End VC_Correctness.
