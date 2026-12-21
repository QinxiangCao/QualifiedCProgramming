From SimpleC.EE.LLM_bench.NOIP.y2012.P1076 Require Import treasure_hunt_goal treasure_hunt_proof_auto treasure_hunt_proof_manual.

Module VC_Correctness : VC_Correct.
  Include array2_strategy_proof.
  Include treasure_hunt_proof_auto.
  Include treasure_hunt_proof_manual.
End VC_Correctness.
