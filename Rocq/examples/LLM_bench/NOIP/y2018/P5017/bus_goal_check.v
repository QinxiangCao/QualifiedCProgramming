From SimpleC.EE.LLM_bench.NOIP.y2018.P5017 Require Import bus_goal bus_proof_auto bus_proof_manual.

Module VC_Correctness : VC_Correct.
  Include bus_proof_auto.
  Include bus_proof_manual.
End VC_Correctness.
