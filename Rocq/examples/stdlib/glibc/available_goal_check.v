From SimpleC.EE.stdlib.glibc Require Import available_goal available_proof_auto available_proof_manual.

Module VC_Correctness : VC_Correct.
  Include available_proof_auto.
  Include available_proof_manual.
End VC_Correctness.
