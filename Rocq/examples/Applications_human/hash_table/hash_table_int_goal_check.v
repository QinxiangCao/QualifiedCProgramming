From SimpleC.EE.Applications_human.hash_table Require Import hash_table_int_goal hash_table_int_proof_auto hash_table_int_proof_manual.

Require Import SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec_proof.
Module VC_Correctness : VC_Correct.
  Include hash_table_int_proof_auto.
  Include hash_table_int_proof_manual.
  Include SimpleC.EE.Applications_human.hash_table.hash_table_h_program_spec_proof.SpecProof.
End VC_Correctness.
