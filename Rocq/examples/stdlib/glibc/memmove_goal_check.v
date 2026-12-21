From SimpleC.EE.stdlib.glibc Require Import memmove_goal memmove_proof_auto memmove_proof_manual.

Require Import SimpleC.EE.stdlib.glibc.memmove_loops_h_program_spec_proof.
Module VC_Correctness : VC_Correct.
  Include memmove_proof_auto.
  Include memmove_proof_manual.
  Include SimpleC.EE.stdlib.glibc.memmove_loops_h_program_spec_proof.SpecProof.
End VC_Correctness.
