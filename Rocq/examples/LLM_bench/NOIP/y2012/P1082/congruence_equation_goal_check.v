From SimpleC.EE.LLM_bench.NOIP.y2012.P1082 Require Import congruence_equation_goal congruence_equation_proof_auto congruence_equation_proof_manual.

Module VC_Correctness : VC_Correct.
  Include congruence_equation_proof_auto.
  Include congruence_equation_proof_manual.
End VC_Correctness.
