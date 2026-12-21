From SimpleC.EE.Applications_human.klibc_qsort Require Import sort_jobs_goal sort_jobs_proof_auto sort_jobs_proof_manual.

Require Import SimpleC.EE.Applications_human.klibc_qsort.qsort_h_program_spec_proof.
Module VC_Correctness : VC_Correct.
  Include sort_jobs_proof_auto.
  Include sort_jobs_proof_manual.
  Include SimpleC.EE.Applications_human.klibc_qsort.qsort_h_program_spec_proof.SpecProof.
End VC_Correctness.
