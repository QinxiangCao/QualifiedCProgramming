From SimpleC.EE.LLM_bench.NOIP.y2014.P1328 Require Import rps_goal rps_proof_auto rps_proof_manual.

Module VC_Correctness : VC_Correct.
  Include rps_proof_auto.
  Include rps_proof_manual.
End VC_Correctness.
