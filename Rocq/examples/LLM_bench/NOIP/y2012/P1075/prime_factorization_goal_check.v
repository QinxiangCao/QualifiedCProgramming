From SimpleC.EE.LLM_bench.NOIP.y2012.P1075 Require Import prime_factorization_goal prime_factorization_proof_auto prime_factorization_proof_manual.

Module VC_Correctness : VC_Correct.
  Include prime_factorization_proof_auto.
  Include prime_factorization_proof_manual.
End VC_Correctness.
