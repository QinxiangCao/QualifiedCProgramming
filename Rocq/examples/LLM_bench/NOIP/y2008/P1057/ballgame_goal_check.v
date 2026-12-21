From SimpleC.EE.LLM_bench.NOIP.y2008.P1057 Require Import ballgame_goal ballgame_proof_auto ballgame_proof_manual.

Module VC_Correctness : VC_Correct.
  Include ballgame_proof_auto.
  Include ballgame_proof_manual.
End VC_Correctness.
