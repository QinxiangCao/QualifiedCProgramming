From SimpleC.EE.LLM_bench.NOIP.y2014.P2118 Require Import ratio_revision_goal ratio_revision_proof_auto ratio_revision_proof_manual.

Module VC_Correctness : VC_Correct.
  Include ratio_revision_proof_auto.
  Include ratio_revision_proof_manual.
End VC_Correctness.
