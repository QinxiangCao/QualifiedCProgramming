From SimpleC.EE.LLM_bench.NOIP.y2010.P1541 Require Import turtle_goal turtle_proof_auto turtle_proof_manual.

Module VC_Correctness : VC_Correct.
  Include turtle_proof_auto.
  Include turtle_proof_manual.
End VC_Correctness.
