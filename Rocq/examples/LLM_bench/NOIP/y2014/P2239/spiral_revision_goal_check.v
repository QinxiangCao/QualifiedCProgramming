From SimpleC.EE.LLM_bench.NOIP.y2014.P2239 Require Import spiral_revision_goal spiral_revision_proof_auto spiral_revision_proof_manual.

Module VC_Correctness : VC_Correct.
  Include spiral_revision_proof_auto.
  Include spiral_revision_proof_manual.
End VC_Correctness.
