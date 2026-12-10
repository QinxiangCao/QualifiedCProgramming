import SimpleC.stdlib.glibc.memmove_goal
import SimpleC.stdlib.glibc.memmove_proof_auto

set_option linter.unusedVariables false

namespace SimpleC.stdlib.glibc.memmove_proof_manual

example : SimpleC.stdlib.glibc.memmove_goal.memmove_return_wit_3_split_goal_1 := by
  sorry

example : SimpleC.stdlib.glibc.memmove_goal.memmove_return_wit_3_split_goal_2 := by
  sorry

example : SimpleC.stdlib.glibc.memmove_goal.memmove_return_wit_4_split_goal_1 := by
  sorry

example : SimpleC.stdlib.glibc.memmove_goal.memmove_return_wit_4_split_goal_2 := by
  sorry

example : SimpleC.stdlib.glibc.memmove_goal.memmove_partial_solve_wit_1_pure_split_goal_1 := by
  sorry

example : SimpleC.stdlib.glibc.memmove_goal.memmove_partial_solve_wit_2_pure_split_goal_1 := by
  sorry


theorem proof_of_memmove_return_wit_3 : SimpleC.stdlib.glibc.memmove_goal.memmove_return_wit_3 := by
  sorry

theorem proof_of_memmove_return_wit_4 : SimpleC.stdlib.glibc.memmove_goal.memmove_return_wit_4 := by
  sorry

theorem proof_of_memmove_partial_solve_wit_1_pure : SimpleC.stdlib.glibc.memmove_goal.memmove_partial_solve_wit_1_pure := by
  sorry

theorem proof_of_memmove_partial_solve_wit_2_pure : SimpleC.stdlib.glibc.memmove_goal.memmove_partial_solve_wit_2_pure := by
  sorry

theorem proof_of_memmove_byte_memory_spec_entail_empty_copy : SimpleC.stdlib.glibc.memmove_goal.memmove_byte_memory_spec_entail_empty_copy := by
  sorry

theorem proof_of_memmove_byte_memory_spec_entail_same_range : SimpleC.stdlib.glibc.memmove_goal.memmove_byte_memory_spec_entail_same_range := by
  sorry

theorem proof_of_memmove_byte_memory_spec_entail_right_overlap : SimpleC.stdlib.glibc.memmove_goal.memmove_byte_memory_spec_entail_right_overlap := by
  sorry

theorem proof_of_memmove_byte_memory_spec_entail_left_overlap : SimpleC.stdlib.glibc.memmove_goal.memmove_byte_memory_spec_entail_left_overlap := by
  sorry

theorem proof_of_memmove_byte_memory_spec_entail_separated : SimpleC.stdlib.glibc.memmove_goal.memmove_byte_memory_spec_entail_separated := by
  sorry

theorem proof_of_mm_copy_forward_default_entail_direction_spec : SimpleC.stdlib.glibc.memmove_goal.mm_copy_forward_default_entail_direction_spec := by
  sorry


end SimpleC.stdlib.glibc.memmove_proof_manual
