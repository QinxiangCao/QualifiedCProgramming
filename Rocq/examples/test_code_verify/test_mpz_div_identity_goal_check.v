From SimpleC.EE.test_code_verify Require Import test_mpz_div_identity_goal test_mpz_div_identity_proof_auto test_mpz_div_identity_proof_manual.

Module VC_Correctness : VC_Correct.
  Include gmp_strategy_proof.
  Include gmp_optional_strategy_proof.
  Include test_mpz_div_identity_proof_auto.
  Include test_mpz_div_identity_proof_manual.
End VC_Correctness.
