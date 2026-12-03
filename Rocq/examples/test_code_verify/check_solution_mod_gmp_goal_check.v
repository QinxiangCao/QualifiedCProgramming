From SimpleC.EE.test_code_verify Require Import check_solution_mod_gmp_goal check_solution_mod_gmp_proof_auto check_solution_mod_gmp_proof_manual.

Module VC_Correctness : VC_Correct.
  Include gmp_strategy_proof.
  Include gmp_optional_strategy_proof.
  Include ge_gmp_array_strategy_proof.
  Include check_solution_mod_gmp_proof_auto.
  Include check_solution_mod_gmp_proof_manual.
End VC_Correctness.
