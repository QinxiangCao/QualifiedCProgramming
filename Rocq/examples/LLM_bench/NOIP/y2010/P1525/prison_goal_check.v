From SimpleC.EE.LLM_bench.NOIP.y2010.P1525 Require Import prison_goal prison_proof_auto prison_proof_manual.

Module VC_Correctness : VC_Correct.
  Include prison_proof_auto.
  Include prison_proof_manual.
End VC_Correctness.
