import SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal
import SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_proof_manual

set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_proof_auto

open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion

local instance : SacContext := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.discretize_goalSacContext
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

theorem proof_of_swap_return_wit_1 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.swap_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_swap_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.swap_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_swap_partial_solve_wit_2 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.swap_partial_solve_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_swap_partial_solve_wit_3 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.swap_partial_solve_wit_3 (programVariables := programVariables) := by
  sorry

theorem proof_of_swap_partial_solve_wit_4 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.swap_partial_solve_wit_4 (programVariables := programVariables) := by
  sorry

theorem proof_of_partition_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.partition_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_partition_safety_wit_2 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.partition_safety_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_partition_safety_wit_3 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.partition_safety_wit_3 (programVariables := programVariables) := by
  sorry

theorem proof_of_partition_safety_wit_4 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.partition_safety_wit_4 (programVariables := programVariables) := by
  sorry

theorem proof_of_partition_safety_wit_5 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.partition_safety_wit_5 (programVariables := programVariables) := by
  sorry

theorem proof_of_partition_safety_wit_6 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.partition_safety_wit_6 (programVariables := programVariables) := by
  sorry

theorem proof_of_partition_safety_wit_7 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.partition_safety_wit_7 (programVariables := programVariables) := by
  sorry

theorem proof_of_partition_safety_wit_8 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.partition_safety_wit_8 (programVariables := programVariables) := by
  sorry

theorem proof_of_partition_safety_wit_9 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.partition_safety_wit_9 (programVariables := programVariables) := by
  sorry

theorem proof_of_partition_safety_wit_10 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.partition_safety_wit_10 (programVariables := programVariables) := by
  LLM_pre_process (first | omega | decide)

export SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_proof_manual (proof_of_partition_safety_wit_11)

theorem proof_of_partition_safety_wit_12 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.partition_safety_wit_12 (programVariables := programVariables) := by
  LLM_pre_process (first | omega | decide)

theorem proof_of_partition_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.partition_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_partition_partial_solve_wit_2 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.partition_partial_solve_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_partition_partial_solve_wit_3 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.partition_partial_solve_wit_3 (programVariables := programVariables) := by
  sorry

theorem proof_of_partition_partial_solve_wit_4 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.partition_partial_solve_wit_4 (programVariables := programVariables) := by
  sorry

theorem proof_of_quicksort_range_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.quicksort_range_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_quicksort_range_safety_wit_2 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.quicksort_range_safety_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_quicksort_range_safety_wit_3 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.quicksort_range_safety_wit_3 (programVariables := programVariables) := by
  sorry

theorem proof_of_quicksort_range_safety_wit_4 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.quicksort_range_safety_wit_4 (programVariables := programVariables) := by
  sorry

theorem proof_of_quicksort_range_safety_wit_5 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.quicksort_range_safety_wit_5 (programVariables := programVariables) := by
  sorry

theorem proof_of_quicksort_range_safety_wit_6 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.quicksort_range_safety_wit_6 (programVariables := programVariables) := by
  sorry

theorem proof_of_quicksort_range_safety_wit_7 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.quicksort_range_safety_wit_7 (programVariables := programVariables) := by
  sorry

theorem proof_of_quicksort_range_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.quicksort_range_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_quicksort_range_partial_solve_wit_2 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.quicksort_range_partial_solve_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_quicksort_range_partial_solve_wit_3 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.quicksort_range_partial_solve_wit_3 (programVariables := programVariables) := by
  sorry

theorem proof_of_quicksort_range_partial_solve_wit_4 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.quicksort_range_partial_solve_wit_4 (programVariables := programVariables) := by
  sorry

theorem proof_of_int_array_quicksort_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.int_array_quicksort_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_int_array_quicksort_safety_wit_2 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.int_array_quicksort_safety_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_int_array_quicksort_safety_wit_3 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.int_array_quicksort_safety_wit_3 (programVariables := programVariables) := by
  sorry

theorem proof_of_int_array_quicksort_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.int_array_quicksort_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_discretize_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.discretize_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_discretize_safety_wit_2 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.discretize_safety_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_discretize_safety_wit_3 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.discretize_safety_wit_3 (programVariables := programVariables) := by
  sorry

theorem proof_of_discretize_safety_wit_4 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.discretize_safety_wit_4 (programVariables := programVariables) := by
  sorry

theorem proof_of_discretize_safety_wit_5 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.discretize_safety_wit_5 (programVariables := programVariables) := by
  sorry

theorem proof_of_discretize_safety_wit_6 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.discretize_safety_wit_6 (programVariables := programVariables) := by
  sorry

theorem proof_of_discretize_safety_wit_7 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.discretize_safety_wit_7 (programVariables := programVariables) := by
  sorry

theorem proof_of_discretize_safety_wit_8 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.discretize_safety_wit_8 (programVariables := programVariables) := by
  sorry

theorem proof_of_discretize_safety_wit_9 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.discretize_safety_wit_9 (programVariables := programVariables) := by
  sorry

theorem proof_of_discretize_safety_wit_10 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.discretize_safety_wit_10 (programVariables := programVariables) := by
  LLM_pre_process (first | omega | decide)

theorem proof_of_discretize_safety_wit_11 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.discretize_safety_wit_11 (programVariables := programVariables) := by
  LLM_pre_process (first | omega | decide)

theorem proof_of_discretize_safety_wit_12 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.discretize_safety_wit_12 (programVariables := programVariables) := by
  LLM_pre_process (first | omega | decide)

theorem proof_of_discretize_safety_wit_13 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.discretize_safety_wit_13 (programVariables := programVariables) := by
  LLM_pre_process (first | omega | decide)

theorem proof_of_discretize_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.discretize_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_discretize_partial_solve_wit_2 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.discretize_partial_solve_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_discretize_partial_solve_wit_3 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.discretize_partial_solve_wit_3 (programVariables := programVariables) := by
  sorry

theorem proof_of_discretize_partial_solve_wit_4 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.discretize_partial_solve_wit_4 (programVariables := programVariables) := by
  sorry

theorem proof_of_discretize_partial_solve_wit_5 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.discretize_partial_solve_wit_5 (programVariables := programVariables) := by
  sorry

theorem proof_of_discretize_partial_solve_wit_6 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.discretize_partial_solve_wit_6 (programVariables := programVariables) := by
  sorry

theorem proof_of_discretize_partial_solve_wit_7 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.discretize_partial_solve_wit_7 (programVariables := programVariables) := by
  sorry

theorem proof_of_query_forward_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.query_forward_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_query_forward_safety_wit_3 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.query_forward_safety_wit_3 (programVariables := programVariables) := by
  sorry

theorem proof_of_query_forward_safety_wit_5 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.query_forward_safety_wit_5 (programVariables := programVariables) := by
  sorry

theorem proof_of_query_forward_safety_wit_6 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.query_forward_safety_wit_6 (programVariables := programVariables) := by
  sorry

theorem proof_of_query_forward_safety_wit_7 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.query_forward_safety_wit_7 (programVariables := programVariables) := by
  sorry

theorem proof_of_query_forward_safety_wit_8 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.query_forward_safety_wit_8 (programVariables := programVariables) := by
  sorry

theorem proof_of_query_forward_safety_wit_9 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.query_forward_safety_wit_9 (programVariables := programVariables) := by
  sorry

theorem proof_of_query_forward_safety_wit_10 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.query_forward_safety_wit_10 (programVariables := programVariables) := by
  sorry

theorem proof_of_query_forward_safety_wit_11 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.query_forward_safety_wit_11 (programVariables := programVariables) := by
  sorry

theorem proof_of_query_forward_safety_wit_12 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.query_forward_safety_wit_12 (programVariables := programVariables) := by
  sorry

theorem proof_of_query_forward_safety_wit_13 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.query_forward_safety_wit_13 (programVariables := programVariables) := by
  sorry

theorem proof_of_query_forward_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.query_forward_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_query_forward_partial_solve_wit_2 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal.query_forward_partial_solve_wit_2 (programVariables := programVariables) := by
  sorry


end SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_proof_auto
