From SimpleC.EE.test_code_verify Require Import mpz_common_divisor_gcd_check_goal mpz_common_divisor_gcd_check_proof_auto mpz_common_divisor_gcd_check_proof_manual.

Module VC_Correctness : VC_Correct.
  Include gmp_strategy_proof.
  Include gmp_optional_strategy_proof.
  Include mpz_common_divisor_gcd_check_proof_auto.
  Include mpz_common_divisor_gcd_check_proof_manual.
End VC_Correctness.
