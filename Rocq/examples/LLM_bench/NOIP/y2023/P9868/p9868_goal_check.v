From SimpleC.EE.LLM_bench.NOIP.y2023.P9868 Require Import p9868_goal p9868_proof_auto p9868_proof_manual.

Module VC_Correctness : VC_Correct.
  Include array2_strategy_proof.
  Include p9868_proof_auto.
  Include p9868_proof_manual.
End VC_Correctness.
