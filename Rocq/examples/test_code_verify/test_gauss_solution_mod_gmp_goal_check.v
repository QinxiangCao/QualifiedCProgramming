From SimpleC.EE.test_code_verify Require Import test_gauss_solution_mod_gmp_goal test_gauss_solution_mod_gmp_proof_auto test_gauss_solution_mod_gmp_proof_manual.

Module VC_Correctness : VC_Correct.
  Include gmp_strategy_proof.
  Include gmp_optional_strategy_proof.
  Include ge_gmp_array_strategy_proof.
  Include test_gauss_solution_mod_gmp_proof_auto.
  Include test_gauss_solution_mod_gmp_proof_manual.
End VC_Correctness.
