From SimpleC.EE.LLM_bench.NOIP.y2020.P7116 Require Import walk_compact_goal walk_compact_proof_auto walk_compact_proof_manual.

Module VC_Correctness : VC_Correct.
  Include common_strategy_proof.
  Include int_array_strategy_proof.
  Include walk_compact_proof_auto.
  Include walk_compact_proof_manual.
End VC_Correctness.
