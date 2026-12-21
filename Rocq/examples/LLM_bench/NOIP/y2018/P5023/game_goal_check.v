From SimpleC.EE.LLM_bench.NOIP.y2018.P5023 Require Import game_goal game_proof_auto game_proof_manual.

Module VC_Correctness : VC_Correct.
  Include array3_strategy_proof.
  Include array2_strategy_proof.
  Include game_proof_auto.
  Include game_proof_manual.
End VC_Correctness.
