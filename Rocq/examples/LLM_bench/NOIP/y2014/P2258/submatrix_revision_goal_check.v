From SimpleC.EE.LLM_bench.NOIP.y2014.P2258 Require Import submatrix_revision_goal submatrix_revision_proof_auto submatrix_revision_proof_manual.

Module VC_Correctness : VC_Correct.
  Include array2_strategy_proof.
  Include submatrix_revision_proof_auto.
  Include submatrix_revision_proof_manual.
End VC_Correctness.
