From SimpleC.EE.LLM_bench.NOIP.y2001.P1026 Require Import p1026_goal p1026_proof_auto p1026_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include undef_int_array_strategy_proof.
  Include mixed_int_array_strategy_proof.
  Include array2_strategy_proof.
  Include array2_char_strategy_proof.
  Include array2_ext_strategy_proof.
  Include p1026_proof_auto.
  Include p1026_proof_manual.
End VC_Correctness.
