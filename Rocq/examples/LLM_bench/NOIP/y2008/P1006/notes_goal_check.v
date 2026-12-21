From SimpleC.EE.LLM_bench.NOIP.y2008.P1006 Require Import notes_goal notes_proof_auto notes_proof_manual.

Module VC_Correctness : VC_Correct.
  Include array2_strategy_proof.
  Include notes_proof_auto.
  Include notes_proof_manual.
End VC_Correctness.
