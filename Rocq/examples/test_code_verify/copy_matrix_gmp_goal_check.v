From SimpleC.EE.test_code_verify Require Import copy_matrix_gmp_goal copy_matrix_gmp_proof_auto copy_matrix_gmp_proof_manual.

Module VC_Correctness : VC_Correct.
  Include gmp_strategy_proof.
  Include gmp_optional_strategy_proof.
  Include ge_gmp_array_strategy_proof.
  Include copy_matrix_gmp_proof_auto.
  Include copy_matrix_gmp_proof_manual.
End VC_Correctness.
