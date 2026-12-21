From SimpleC.EE.LLM_bench.NOIP.y2012.P1083 Require Import classroom_borrowing_goal classroom_borrowing_proof_auto classroom_borrowing_proof_manual.

Module VC_Correctness : VC_Correct.
  Include classroom_borrowing_proof_auto.
  Include classroom_borrowing_proof_manual.
End VC_Correctness.
