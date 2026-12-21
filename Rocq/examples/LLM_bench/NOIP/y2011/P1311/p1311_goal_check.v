From SimpleC.EE.LLM_bench.NOIP.y2011.P1311 Require Import p1311_goal p1311_proof_auto p1311_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include p1311_proof_auto.
  Include p1311_proof_manual.
End VC_Correctness.
