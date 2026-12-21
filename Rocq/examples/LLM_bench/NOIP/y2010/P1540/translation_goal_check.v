From SimpleC.EE.LLM_bench.NOIP.y2010.P1540 Require Import translation_goal translation_proof_auto translation_proof_manual.

Module VC_Correctness : VC_Correct.
  Include translation_proof_auto.
  Include translation_proof_manual.
End VC_Correctness.
