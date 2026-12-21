import SimpleC.stdlib.glibc.strlen_word_goal

set_option linter.unusedVariables false

namespace SimpleC.stdlib.glibc.strlen_word_proof_auto

open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion

local instance : SacContext := SimpleC.stdlib.glibc.strlen_word_goal.strlen_word_goalSacContext
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch64⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.LittleEndian⟩

theorem proof_of_sl_first_zero_safety_wit_1 [programVariables : CEnv] : SimpleC.stdlib.glibc.strlen_word_goal.sl_first_zero_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_sl_first_zero_safety_wit_2 [programVariables : CEnv] : SimpleC.stdlib.glibc.strlen_word_goal.sl_first_zero_safety_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_sl_first_zero_safety_wit_3 [programVariables : CEnv] : SimpleC.stdlib.glibc.strlen_word_goal.sl_first_zero_safety_wit_3 (programVariables := programVariables) := by
  sorry

theorem proof_of_sl_first_zero_safety_wit_4 [programVariables : CEnv] : SimpleC.stdlib.glibc.strlen_word_goal.sl_first_zero_safety_wit_4 (programVariables := programVariables) := by
  sorry

theorem proof_of_sl_first_zero_safety_wit_5 [programVariables : CEnv] : SimpleC.stdlib.glibc.strlen_word_goal.sl_first_zero_safety_wit_5 (programVariables := programVariables) := by
  sorry

theorem proof_of_sl_first_zero_safety_wit_6 [programVariables : CEnv] : SimpleC.stdlib.glibc.strlen_word_goal.sl_first_zero_safety_wit_6 (programVariables := programVariables) := by
  sorry

theorem proof_of_sl_first_zero_safety_wit_7 [programVariables : CEnv] : SimpleC.stdlib.glibc.strlen_word_goal.sl_first_zero_safety_wit_7 (programVariables := programVariables) := by
  sorry

theorem proof_of_sl_first_zero_safety_wit_8 [programVariables : CEnv] : SimpleC.stdlib.glibc.strlen_word_goal.sl_first_zero_safety_wit_8 (programVariables := programVariables) := by
  sorry

theorem proof_of_sl_first_zero_safety_wit_9 [programVariables : CEnv] : SimpleC.stdlib.glibc.strlen_word_goal.sl_first_zero_safety_wit_9 (programVariables := programVariables) := by
  sorry

theorem proof_of_sl_first_zero_safety_wit_10 [programVariables : CEnv] : SimpleC.stdlib.glibc.strlen_word_goal.sl_first_zero_safety_wit_10 (programVariables := programVariables) := by
  sorry

theorem proof_of_sl_first_zero_safety_wit_11 [programVariables : CEnv] : SimpleC.stdlib.glibc.strlen_word_goal.sl_first_zero_safety_wit_11 (programVariables := programVariables) := by
  sorry

theorem proof_of_sl_first_zero_safety_wit_12 [programVariables : CEnv] : SimpleC.stdlib.glibc.strlen_word_goal.sl_first_zero_safety_wit_12 (programVariables := programVariables) := by
  sorry

theorem proof_of_strlen_word_safety_wit_1 [programVariables : CEnv] : SimpleC.stdlib.glibc.strlen_word_goal.strlen_word_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_strlen_word_safety_wit_2 [programVariables : CEnv] : SimpleC.stdlib.glibc.strlen_word_goal.strlen_word_safety_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_strlen_word_safety_wit_3 [programVariables : CEnv] : SimpleC.stdlib.glibc.strlen_word_goal.strlen_word_safety_wit_3 (programVariables := programVariables) := by
  sorry

theorem proof_of_strlen_word_safety_wit_4 [programVariables : CEnv] : SimpleC.stdlib.glibc.strlen_word_goal.strlen_word_safety_wit_4 (programVariables := programVariables) := by
  sorry

theorem proof_of_strlen_word_safety_wit_5 [programVariables : CEnv] : SimpleC.stdlib.glibc.strlen_word_goal.strlen_word_safety_wit_5 (programVariables := programVariables) := by
  sorry

theorem proof_of_strlen_word_safety_wit_6 [programVariables : CEnv] : SimpleC.stdlib.glibc.strlen_word_goal.strlen_word_safety_wit_6 (programVariables := programVariables) := by
  sorry

theorem proof_of_strlen_word_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.stdlib.glibc.strlen_word_goal.strlen_word_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_strlen_word_partial_solve_wit_2 [programVariables : CEnv] : SimpleC.stdlib.glibc.strlen_word_goal.strlen_word_partial_solve_wit_2 (programVariables := programVariables) := by
  sorry


end SimpleC.stdlib.glibc.strlen_word_proof_auto
