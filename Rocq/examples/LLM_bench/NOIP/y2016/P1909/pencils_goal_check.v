From SimpleC.EE.LLM_bench.NOIP.y2016.P1909 Require Import pencils_goal pencils_proof_auto pencils_proof_manual.

Module VC_Correctness : VC_Correct.
  Include pencils_proof_auto.
  Include pencils_proof_manual.
End VC_Correctness.
