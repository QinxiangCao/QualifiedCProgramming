From SimpleC.EE.Applications_human.klibc_qsort Require Import qsort_int_goal qsort_int_proof_auto qsort_int_proof_manual.

Module VC_Correctness : VC_Correct.
  Include qsort_int_proof_auto.
  Include qsort_int_proof_manual.
End VC_Correctness.
