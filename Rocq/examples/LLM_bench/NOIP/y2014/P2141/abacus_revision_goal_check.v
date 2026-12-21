From SimpleC.EE.LLM_bench.NOIP.y2014.P2141 Require Import abacus_revision_goal abacus_revision_proof_auto abacus_revision_proof_manual.

Module VC_Correctness : VC_Correct.
  Include abacus_revision_proof_auto.
  Include abacus_revision_proof_manual.
End VC_Correctness.
