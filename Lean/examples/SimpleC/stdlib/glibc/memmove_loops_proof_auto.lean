import SimpleC.stdlib.glibc.memmove_loops_goal

set_option linter.unusedVariables false

namespace SimpleC.stdlib.glibc.memmove_loops_proof_auto

open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion

local instance : SacContext := SimpleC.stdlib.glibc.memmove_loops_goal.memmove_loops_goalSacContext
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch64⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.LittleEndian⟩

theorem proof_of_mm_copy_forward_safety_wit_1 [programVariables : CEnv] : SimpleC.stdlib.glibc.memmove_loops_goal.mm_copy_forward_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_mm_copy_forward_safety_wit_2 [programVariables : CEnv] : SimpleC.stdlib.glibc.memmove_loops_goal.mm_copy_forward_safety_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_mm_copy_forward_safety_wit_3 [programVariables : CEnv] : SimpleC.stdlib.glibc.memmove_loops_goal.mm_copy_forward_safety_wit_3 (programVariables := programVariables) := by
  sorry

theorem proof_of_mm_copy_forward_safety_wit_4 [programVariables : CEnv] : SimpleC.stdlib.glibc.memmove_loops_goal.mm_copy_forward_safety_wit_4 (programVariables := programVariables) := by
  sorry

theorem proof_of_mm_copy_forward_safety_wit_5 [programVariables : CEnv] : SimpleC.stdlib.glibc.memmove_loops_goal.mm_copy_forward_safety_wit_5 (programVariables := programVariables) := by
  sorry

theorem proof_of_mm_copy_forward_safety_wit_6 [programVariables : CEnv] : SimpleC.stdlib.glibc.memmove_loops_goal.mm_copy_forward_safety_wit_6 (programVariables := programVariables) := by
  sorry

theorem proof_of_mm_copy_forward_safety_wit_7 [programVariables : CEnv] : SimpleC.stdlib.glibc.memmove_loops_goal.mm_copy_forward_safety_wit_7 (programVariables := programVariables) := by
  sorry

theorem proof_of_mm_copy_forward_safety_wit_8 [programVariables : CEnv] : SimpleC.stdlib.glibc.memmove_loops_goal.mm_copy_forward_safety_wit_8 (programVariables := programVariables) := by
  sorry

theorem proof_of_mm_copy_forward_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.stdlib.glibc.memmove_loops_goal.mm_copy_forward_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_mm_copy_forward_partial_solve_wit_2 [programVariables : CEnv] : SimpleC.stdlib.glibc.memmove_loops_goal.mm_copy_forward_partial_solve_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_mm_copy_forward_partial_solve_wit_3 [programVariables : CEnv] : SimpleC.stdlib.glibc.memmove_loops_goal.mm_copy_forward_partial_solve_wit_3 (programVariables := programVariables) := by
  sorry

theorem proof_of_mm_copy_forward_partial_solve_wit_4 [programVariables : CEnv] : SimpleC.stdlib.glibc.memmove_loops_goal.mm_copy_forward_partial_solve_wit_4 (programVariables := programVariables) := by
  sorry

theorem proof_of_mm_copy_backward_safety_wit_1 [programVariables : CEnv] : SimpleC.stdlib.glibc.memmove_loops_goal.mm_copy_backward_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_mm_copy_backward_safety_wit_2 [programVariables : CEnv] : SimpleC.stdlib.glibc.memmove_loops_goal.mm_copy_backward_safety_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_mm_copy_backward_safety_wit_3 [programVariables : CEnv] : SimpleC.stdlib.glibc.memmove_loops_goal.mm_copy_backward_safety_wit_3 (programVariables := programVariables) := by
  sorry

theorem proof_of_mm_copy_backward_safety_wit_4 [programVariables : CEnv] : SimpleC.stdlib.glibc.memmove_loops_goal.mm_copy_backward_safety_wit_4 (programVariables := programVariables) := by
  sorry

theorem proof_of_mm_copy_backward_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.stdlib.glibc.memmove_loops_goal.mm_copy_backward_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_mm_copy_backward_partial_solve_wit_2 [programVariables : CEnv] : SimpleC.stdlib.glibc.memmove_loops_goal.mm_copy_backward_partial_solve_wit_2 (programVariables := programVariables) := by
  sorry


end SimpleC.stdlib.glibc.memmove_loops_proof_auto
