From SimpleC.EE.Applications_human.klibc_qsort Require Import sort_uchars_goal sort_uchars_proof_auto sort_uchars_proof_manual.

Module VC_Correctness : VC_Correct.
  Include sort_uchars_proof_auto.
  Include sort_uchars_proof_manual.
End VC_Correctness.
