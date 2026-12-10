From SimpleC.EE.Applications_human.klibc_qsort Require Import sort_jobs_goal sort_jobs_proof_auto sort_jobs_proof_manual.

Module VC_Correctness : VC_Correct.
  Include sort_jobs_proof_auto.
  Include sort_jobs_proof_manual.
End VC_Correctness.
