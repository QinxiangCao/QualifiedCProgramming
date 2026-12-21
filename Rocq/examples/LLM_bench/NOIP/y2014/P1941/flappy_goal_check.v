From SimpleC.EE.LLM_bench.NOIP.y2014.P1941 Require Import flappy_goal flappy_proof_auto flappy_proof_manual.

Module VC_Correctness : VC_Correct.
  Include flappy_proof_auto.
  Include flappy_proof_manual.
End VC_Correctness.
