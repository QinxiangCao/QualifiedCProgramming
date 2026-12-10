From SimpleC.EE.LLM_bench.NOIP.y2000.P1017 Require Import P1017_goal P1017_proof_auto P1017_proof_manual.

Module VC_Correctness : VC_Correct.
  Include P1017_proof_auto.
  Include P1017_proof_manual.
End VC_Correctness.
