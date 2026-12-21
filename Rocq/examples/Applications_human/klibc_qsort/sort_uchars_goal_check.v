From SimpleC.EE.Applications_human.klibc_qsort Require Import sort_uchars_goal sort_uchars_proof_auto sort_uchars_proof_manual.

Require Import SimpleC.EE.Applications_human.klibc_qsort.qsort_h_program_spec_proof.
Module VC_Correctness : VC_Correct.
  Include sort_uchars_proof_auto.
  Include sort_uchars_proof_manual.
  Include SimpleC.EE.Applications_human.klibc_qsort.qsort_h_program_spec_proof.SpecProof.
End VC_Correctness.
