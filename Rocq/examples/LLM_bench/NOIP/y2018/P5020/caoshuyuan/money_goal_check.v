From SimpleC.EE.LLM_bench.NOIP.y2018.P5020.caoshuyuan Require Import money_goal money_proof_auto money_proof_manual.

Module VC_Correctness : VC_Correct.
  Include money_proof_auto.
  Include money_proof_manual.
End VC_Correctness.
