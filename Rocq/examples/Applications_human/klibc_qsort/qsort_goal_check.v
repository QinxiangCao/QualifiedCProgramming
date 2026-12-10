From SimpleC.EE.Applications_human.klibc_qsort Require Import qsort_goal qsort_proof_auto qsort_proof_manual.

Module VC_Correctness : VC_Correct.
  Include qsort_proof_auto.
  Include qsort_proof_manual.
End VC_Correctness.
