From SimpleC.EE.LLM_bench.NOIP.y2026.P18116 Require Import brave_goal brave_proof_auto brave_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include brave_proof_auto.
  Include brave_proof_manual.
End VC_Correctness.
