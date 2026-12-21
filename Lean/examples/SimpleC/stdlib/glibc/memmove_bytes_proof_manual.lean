import SimpleC.stdlib.glibc.memmove_bytes_goal
import SimpleC.stdlib.glibc.memmove_bytes_proof_auto

set_option linter.unusedVariables false

namespace SimpleC.stdlib.glibc.memmove_bytes_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]

example : SimpleC.stdlib.glibc.memmove_bytes_goal.mm_load_byte_return_wit_1_split_goal_1 := by
  sorry

example : SimpleC.stdlib.glibc.memmove_bytes_goal.mm_load_byte_return_wit_1_split_goal_2 := by
  sorry

example : SimpleC.stdlib.glibc.memmove_bytes_goal.mm_load_byte_return_wit_1_split_goal_spatial := by
  sorry

example : SimpleC.stdlib.glibc.memmove_bytes_goal.mm_load_byte_return_wit_2_split_goal_1 := by
  sorry

example : SimpleC.stdlib.glibc.memmove_bytes_goal.mm_load_byte_return_wit_2_split_goal_2 := by
  sorry

example : SimpleC.stdlib.glibc.memmove_bytes_goal.mm_load_byte_return_wit_2_split_goal_spatial := by
  sorry

example : SimpleC.stdlib.glibc.memmove_bytes_goal.mm_store_byte_return_wit_1_split_goal_1 := by
  sorry

example : SimpleC.stdlib.glibc.memmove_bytes_goal.mm_store_byte_return_wit_1_split_goal_spatial := by
  sorry

example : SimpleC.stdlib.glibc.memmove_bytes_goal.mm_store_byte_return_wit_2_split_goal_1 := by
  sorry

example : SimpleC.stdlib.glibc.memmove_bytes_goal.mm_store_byte_return_wit_2_split_goal_spatial := by
  sorry


theorem proof_of_mm_load_byte_entail_wit_1 : SimpleC.stdlib.glibc.memmove_bytes_goal.mm_load_byte_entail_wit_1 := by
  sorry

theorem proof_of_mm_load_byte_return_wit_1 : SimpleC.stdlib.glibc.memmove_bytes_goal.mm_load_byte_return_wit_1 := by
  sorry

theorem proof_of_mm_load_byte_return_wit_2 : SimpleC.stdlib.glibc.memmove_bytes_goal.mm_load_byte_return_wit_2 := by
  sorry

theorem proof_of_mm_store_byte_entail_wit_1 : SimpleC.stdlib.glibc.memmove_bytes_goal.mm_store_byte_entail_wit_1 := by
  sorry

theorem proof_of_mm_store_byte_return_wit_1 : SimpleC.stdlib.glibc.memmove_bytes_goal.mm_store_byte_return_wit_1 := by
  sorry

theorem proof_of_mm_store_byte_return_wit_2 : SimpleC.stdlib.glibc.memmove_bytes_goal.mm_store_byte_return_wit_2 := by
  sorry


end SimpleC.stdlib.glibc.memmove_bytes_proof_manual
