From SimpleC.EE.LLM_bench.NOIP.y2022.P8866 Require Import meow_goal meow_proof_auto meow_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include array2_strategy_proof.
  Include meow_proof_auto.
  Include meow_proof_manual.
End VC_Correctness.
