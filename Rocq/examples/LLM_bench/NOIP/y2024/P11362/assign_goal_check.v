From SimpleC.EE.LLM_bench.NOIP.y2024.P11362 Require Import assign_goal assign_proof_auto assign_proof_manual.

Module VC_Correctness : VC_Correct.
  Include common_strategy_proof.
  Include int_array_strategy_proof.
  Include assign_proof_auto.
  Include assign_proof_manual.
End VC_Correctness.
