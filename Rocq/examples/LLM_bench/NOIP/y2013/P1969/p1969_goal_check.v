From SimpleC.EE.LLM_bench.NOIP.y2013.P1969 Require Import p1969_goal p1969_proof_auto p1969_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include p1969_proof_auto.
  Include p1969_proof_manual.
End VC_Correctness.
