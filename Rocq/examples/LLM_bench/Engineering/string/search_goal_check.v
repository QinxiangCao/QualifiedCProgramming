(* Generated with explicit manual field ownership in scripts/generation_tasks.py.
   Automatic aliases exclude the configured, proved manual fields. *)
From SimpleC.EE.LLM_bench.Engineering.string Require Import search_goal search_proof_auto search_proof_manual.

Module VC_Correctness : VC_Correct.
  Include string_strategy_proof.
  Definition proof_of_memchr_safety_wit_1 := search_proof_auto.proof_of_memchr_safety_wit_1.
  Definition proof_of_memchr_safety_wit_2 := search_proof_auto.proof_of_memchr_safety_wit_2.
  Definition proof_of_memchr_safety_wit_3 := search_proof_auto.proof_of_memchr_safety_wit_3.
  Definition proof_of_memchr_safety_wit_4 := search_proof_auto.proof_of_memchr_safety_wit_4.
  Definition proof_of_memchr_partial_solve_wit_1 := search_proof_auto.proof_of_memchr_partial_solve_wit_1.
  Definition proof_of_strchr_safety_wit_1 := search_proof_auto.proof_of_strchr_safety_wit_1.
  Definition proof_of_strchr_safety_wit_2 := search_proof_auto.proof_of_strchr_safety_wit_2.
  Definition proof_of_strchr_safety_wit_3 := search_proof_auto.proof_of_strchr_safety_wit_3.
  Definition proof_of_strchr_safety_wit_4 := search_proof_auto.proof_of_strchr_safety_wit_4.
  Definition proof_of_strchr_safety_wit_5 := search_proof_auto.proof_of_strchr_safety_wit_5.
  Definition proof_of_strchr_safety_wit_6 := search_proof_auto.proof_of_strchr_safety_wit_6.
  Definition proof_of_memchr_entail_wit_2 := search_proof_manual.verified_memchr_entail_wit_2.
  Include search_proof_manual.
End VC_Correctness.
