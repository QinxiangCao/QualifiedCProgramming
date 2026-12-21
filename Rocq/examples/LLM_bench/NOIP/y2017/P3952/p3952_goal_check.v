From SimpleC.EE.LLM_bench.NOIP.y2017.P3952 Require Import p3952_goal p3952_proof_auto p3952_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include p3952_proof_auto.
  Include p3952_proof_manual.
End VC_Correctness.
