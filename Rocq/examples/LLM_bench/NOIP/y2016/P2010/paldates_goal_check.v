From SimpleC.EE.LLM_bench.NOIP.y2016.P2010 Require Import paldates_goal paldates_proof_auto paldates_proof_manual.

Module VC_Correctness : VC_Correct.
  Include paldates_proof_auto.
  Include paldates_proof_manual.
End VC_Correctness.
