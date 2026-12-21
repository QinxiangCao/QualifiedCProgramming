From SimpleC.EE.LLM_bench.NOIP.y2014.P2312 Require Import equation_fast_goal equation_fast_proof_auto equation_fast_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include equation_fast_proof_auto.
  Include equation_fast_proof_manual.
End VC_Correctness.
