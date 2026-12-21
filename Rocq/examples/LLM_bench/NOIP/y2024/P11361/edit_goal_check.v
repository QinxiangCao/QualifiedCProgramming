From SimpleC.EE.LLM_bench.NOIP.y2024.P11361 Require Import edit_goal edit_proof_auto edit_proof_manual.

Module VC_Correctness : VC_Correct.
  Include common_strategy_proof.
  Include char_array_strategy_proof.
  Include int_array_strategy_proof.
  Include edit_proof_auto.
  Include edit_proof_manual.
End VC_Correctness.
