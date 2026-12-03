From SimpleC.EE.test_code_verify Require Import free_matrix_gmp_goal free_matrix_gmp_proof_auto free_matrix_gmp_proof_manual.

Module VC_Correctness : VC_Correct.
  Include gmp_strategy_proof.
  Include gmp_optional_strategy_proof.
  Include ge_gmp_array_strategy_proof.
  Include free_matrix_gmp_proof_auto.
  Include free_matrix_gmp_proof_manual.
End VC_Correctness.
