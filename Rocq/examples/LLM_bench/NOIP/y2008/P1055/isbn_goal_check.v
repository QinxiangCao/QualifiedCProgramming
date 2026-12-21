From SimpleC.EE.LLM_bench.NOIP.y2008.P1055 Require Import isbn_goal isbn_proof_auto isbn_proof_manual.

Module VC_Correctness : VC_Correct.
  Include isbn_proof_auto.
  Include isbn_proof_manual.
End VC_Correctness.
