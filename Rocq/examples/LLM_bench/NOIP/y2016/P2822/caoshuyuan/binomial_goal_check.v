From SimpleC.EE.LLM_bench.NOIP.y2016.P2822.caoshuyuan Require Import binomial_goal binomial_proof_auto binomial_proof_manual.

Module VC_Correctness : VC_Correct.
  Include array2_strategy_proof.
  Include binomial_proof_auto.
  Include binomial_proof_manual.
End VC_Correctness.
