From SimpleC.EE.LLM_bench.NOIP.y2018.P5015 Require Import title_goal title_proof_auto title_proof_manual.

Module VC_Correctness : VC_Correct.
  Include string_strategy_proof.
  Include title_proof_auto.
  Include title_proof_manual.
End VC_Correctness.
