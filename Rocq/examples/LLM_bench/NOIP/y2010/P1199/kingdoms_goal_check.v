From SimpleC.EE.LLM_bench.NOIP.y2010.P1199 Require Import kingdoms_goal kingdoms_proof_auto kingdoms_proof_manual.

Module VC_Correctness : VC_Correct.
  Include kingdoms_proof_auto.
  Include kingdoms_proof_manual.
End VC_Correctness.
