From SimpleC.EE.LLM_bench.NOIP.y2021.P7961 Require Import p7961_goal p7961_proof_auto p7961_proof_manual.

Module VC_Correctness : VC_Correct.
  Include array3_strategy_proof.
  Include array2_strategy_proof.
  Include p7961_proof_auto.
  Include p7961_proof_manual.
End VC_Correctness.
