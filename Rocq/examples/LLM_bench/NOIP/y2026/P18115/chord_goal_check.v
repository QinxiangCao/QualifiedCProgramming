From SimpleC.EE.LLM_bench.NOIP.y2026.P18115 Require Import chord_goal chord_proof_auto chord_proof_manual.

Module VC_Correctness : VC_Correct.
  Include chord_proof_auto.
  Include chord_proof_manual.
End VC_Correctness.
