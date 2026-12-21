From SimpleC.EE.Applications_human.klibc_qsort Require Import qsort_int_goal qsort_int_proof_auto qsort_int_proof_manual.

Require Import SimpleC.EE.Applications_human.klibc_qsort.qsort_h_program_spec_proof.
Module VC_Correctness : VC_Correct.
  Include qsort_int_proof_auto.
  Include qsort_int_proof_manual.
  Include SimpleC.EE.Applications_human.klibc_qsort.qsort_h_program_spec_proof.SpecProof.
End VC_Correctness.
