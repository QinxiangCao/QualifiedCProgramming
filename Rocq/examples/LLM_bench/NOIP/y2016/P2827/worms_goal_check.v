From SimpleC.EE.LLM_bench.NOIP.y2016.P2827 Require Import worms_goal worms_proof_auto worms_proof_manual.

Module VC_Correctness : VC_Correct.
  Include worms_proof_auto.
  Include worms_proof_manual.
End VC_Correctness.
