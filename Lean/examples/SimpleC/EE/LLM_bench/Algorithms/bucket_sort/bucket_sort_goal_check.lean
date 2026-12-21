import SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto
import SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_manual

namespace SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_goal_check

open SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto
open SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_manual

open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion

def VC_Correctness [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_goal.VC_Correct (programVariables := programVariables) where
  proof_of_sort_safety_wit_1 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_safety_wit_1
  proof_of_sort_safety_wit_2 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_safety_wit_2
  proof_of_sort_safety_wit_3 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_safety_wit_3
  proof_of_sort_safety_wit_4 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_safety_wit_4
  proof_of_sort_safety_wit_5 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_safety_wit_5
  proof_of_sort_safety_wit_6 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_safety_wit_6
  proof_of_sort_safety_wit_7 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_safety_wit_7
  proof_of_sort_safety_wit_8 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_safety_wit_8
  proof_of_sort_safety_wit_9 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_safety_wit_9
  proof_of_sort_safety_wit_10 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_safety_wit_10
  proof_of_sort_safety_wit_11 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_safety_wit_11
  proof_of_sort_safety_wit_12 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_safety_wit_12
  proof_of_sort_safety_wit_13 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_safety_wit_13
  proof_of_sort_safety_wit_14 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_safety_wit_14
  proof_of_sort_safety_wit_15 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_safety_wit_15
  proof_of_sort_safety_wit_16 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_safety_wit_16
  proof_of_sort_safety_wit_17 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_safety_wit_17
  proof_of_sort_safety_wit_18 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_safety_wit_18
  proof_of_sort_safety_wit_19 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_safety_wit_19
  proof_of_sort_safety_wit_21 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_safety_wit_21
  proof_of_sort_safety_wit_22 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_safety_wit_22
  proof_of_sort_safety_wit_23 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_safety_wit_23
  proof_of_sort_safety_wit_24 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_safety_wit_24
  proof_of_sort_safety_wit_25 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_safety_wit_25
  proof_of_sort_safety_wit_27 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_safety_wit_27
  proof_of_sort_safety_wit_28 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_safety_wit_28
  proof_of_sort_safety_wit_29 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_safety_wit_29
  proof_of_sort_safety_wit_30 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_safety_wit_30
  proof_of_sort_safety_wit_31 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_safety_wit_31
  proof_of_sort_safety_wit_32 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_safety_wit_32
  proof_of_sort_safety_wit_33 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_safety_wit_33
  proof_of_sort_safety_wit_34 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_safety_wit_34
  proof_of_sort_safety_wit_35 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_safety_wit_35
  proof_of_sort_safety_wit_36 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_safety_wit_36
  proof_of_sort_safety_wit_37 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_safety_wit_37
  proof_of_sort_safety_wit_38 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_safety_wit_38
  proof_of_sort_safety_wit_39 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_safety_wit_39
  proof_of_sort_safety_wit_40 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_safety_wit_40
  proof_of_sort_safety_wit_41 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_safety_wit_41
  proof_of_sort_safety_wit_42 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_safety_wit_42
  proof_of_sort_safety_wit_43 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_safety_wit_43
  proof_of_sort_safety_wit_44 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_safety_wit_44
  proof_of_sort_safety_wit_45 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_safety_wit_45
  proof_of_sort_partial_solve_wit_1 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_partial_solve_wit_1
  proof_of_sort_partial_solve_wit_2 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_partial_solve_wit_2
  proof_of_sort_partial_solve_wit_3 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_partial_solve_wit_3
  proof_of_sort_partial_solve_wit_4 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_partial_solve_wit_4
  proof_of_sort_partial_solve_wit_5 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_partial_solve_wit_5
  proof_of_sort_partial_solve_wit_6 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_partial_solve_wit_6
  proof_of_sort_partial_solve_wit_7 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_partial_solve_wit_7
  proof_of_sort_partial_solve_wit_8 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_partial_solve_wit_8
  proof_of_sort_partial_solve_wit_9 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_partial_solve_wit_9
  proof_of_sort_partial_solve_wit_10 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_partial_solve_wit_10
  proof_of_sort_partial_solve_wit_11 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_partial_solve_wit_11
  proof_of_sort_partial_solve_wit_12 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_partial_solve_wit_12
  proof_of_sort_partial_solve_wit_13 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_partial_solve_wit_13
  proof_of_sort_partial_solve_wit_14 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_partial_solve_wit_14
  proof_of_sort_partial_solve_wit_15 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_auto.proof_of_sort_partial_solve_wit_15
  proof_of_sort_safety_wit_20 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_manual.proof_of_sort_safety_wit_20
  proof_of_sort_safety_wit_26 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_manual.proof_of_sort_safety_wit_26
  proof_of_sort_entail_wit_1 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_manual.proof_of_sort_entail_wit_1
  proof_of_sort_entail_wit_2_1 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_manual.proof_of_sort_entail_wit_2_1
  proof_of_sort_entail_wit_2_2 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_manual.proof_of_sort_entail_wit_2_2
  proof_of_sort_entail_wit_3 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_manual.proof_of_sort_entail_wit_3
  proof_of_sort_entail_wit_4 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_manual.proof_of_sort_entail_wit_4
  proof_of_sort_entail_wit_5 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_manual.proof_of_sort_entail_wit_5
  proof_of_sort_entail_wit_6 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_manual.proof_of_sort_entail_wit_6
  proof_of_sort_entail_wit_7 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_manual.proof_of_sort_entail_wit_7
  proof_of_sort_entail_wit_8 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_manual.proof_of_sort_entail_wit_8
  proof_of_sort_entail_wit_9 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_manual.proof_of_sort_entail_wit_9
  proof_of_sort_entail_wit_10 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_manual.proof_of_sort_entail_wit_10
  proof_of_sort_entail_wit_11 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_manual.proof_of_sort_entail_wit_11
  proof_of_sort_entail_wit_12 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_manual.proof_of_sort_entail_wit_12
  proof_of_sort_entail_wit_13 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_manual.proof_of_sort_entail_wit_13
  proof_of_sort_entail_wit_14 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_manual.proof_of_sort_entail_wit_14
  proof_of_sort_entail_wit_15 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_manual.proof_of_sort_entail_wit_15
  proof_of_sort_entail_wit_16 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_manual.proof_of_sort_entail_wit_16
  proof_of_sort_return_wit_1 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_manual.proof_of_sort_return_wit_1
  proof_of_sort_return_wit_2 := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_proof_manual.proof_of_sort_return_wit_2

end SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_goal_check
