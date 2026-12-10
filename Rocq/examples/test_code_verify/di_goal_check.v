From SimpleC.EE.test_code_verify Require Import di_goal di_proof_auto di_proof_manual.

Module VC_Correctness : VC_Correct.
  Include gmp_strategy_proof.
  Include gmp_optional_strategy_proof.
  Include di_proof_auto.
  Include di_proof_manual.
End VC_Correctness.
