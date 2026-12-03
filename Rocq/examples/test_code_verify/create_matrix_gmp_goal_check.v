From SimpleC.EE.test_code_verify Require Import create_matrix_gmp_goal create_matrix_gmp_proof_auto create_matrix_gmp_proof_manual.

Module VC_Correctness : VC_Correct.
  Include gmp_strategy_proof.
  Include gmp_optional_strategy_proof.
  Include ge_gmp_array_strategy_proof.
  Include create_matrix_gmp_proof_auto.
  Include create_matrix_gmp_proof_manual.
End VC_Correctness.
