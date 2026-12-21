From SimpleC.EE.LLM_bench.NOIP.y2016.P2822 Require Import P2822_goal P2822_proof_auto P2822_proof_manual.

Module VC_Correctness : VC_Correct.
  Include array2_strategy_proof.
  Include array2_char_strategy_proof.
  Include array2_ext_strategy_proof.
  Include P2822_proof_auto.
  Include P2822_proof_manual.
End VC_Correctness.
