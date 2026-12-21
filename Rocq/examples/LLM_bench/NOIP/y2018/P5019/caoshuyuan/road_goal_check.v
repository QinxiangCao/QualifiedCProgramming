From SimpleC.EE.LLM_bench.NOIP.y2018.P5019.caoshuyuan Require Import road_goal road_proof_auto road_proof_manual.

Module VC_Correctness : VC_Correct.
  Include road_proof_auto.
  Include road_proof_manual.
End VC_Correctness.
