From SimpleC.EE.LLM_bench.NOIP.y2008.P1056 Require Import seating_goal seating_proof_auto seating_proof_manual.

Module VC_Correctness : VC_Correct.
  Include seating_proof_auto.
  Include seating_proof_manual.
End VC_Correctness.
