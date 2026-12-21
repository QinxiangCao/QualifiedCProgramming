From SimpleC.EE.LLM_bench.NOIP.y2020.P7115 Require Import ball_goal ball_proof_auto ball_proof_manual.

Module VC_Correctness : VC_Correct.
  Include common_strategy_proof.
  Include int_array_strategy_proof.
  Include array2_strategy_proof.
  Include ball_proof_auto.
  Include ball_proof_manual.
End VC_Correctness.
