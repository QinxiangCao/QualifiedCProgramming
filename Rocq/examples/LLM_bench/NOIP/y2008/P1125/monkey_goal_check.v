From SimpleC.EE.LLM_bench.NOIP.y2008.P1125 Require Import monkey_goal monkey_proof_auto monkey_proof_manual.

Module VC_Correctness : VC_Correct.
  Include monkey_proof_auto.
  Include monkey_proof_manual.
End VC_Correctness.
