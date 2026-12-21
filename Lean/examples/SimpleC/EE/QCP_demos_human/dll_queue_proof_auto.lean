import SimpleC.EE.QCP_demos_human.dll_queue_goal

set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_human.dll_queue_proof_auto

open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion

local instance : SacContext := SimpleC.EE.QCP_demos_human.dll_queue_goal.dll_queue_goalSacContext
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

theorem proof_of_enqueue_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.dll_queue_goal.enqueue_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_enqueue_safety_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.dll_queue_goal.enqueue_safety_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_enqueue_safety_wit_3 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.dll_queue_goal.enqueue_safety_wit_3 (programVariables := programVariables) := by
  sorry

theorem proof_of_enqueue_safety_wit_4 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.dll_queue_goal.enqueue_safety_wit_4 (programVariables := programVariables) := by
  sorry

theorem proof_of_enqueue_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.dll_queue_goal.enqueue_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_enqueue_partial_solve_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.dll_queue_goal.enqueue_partial_solve_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_enqueue_partial_solve_wit_3 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.dll_queue_goal.enqueue_partial_solve_wit_3 (programVariables := programVariables) := by
  sorry

theorem proof_of_dequeue_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.dll_queue_goal.dequeue_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_dequeue_safety_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.dll_queue_goal.dequeue_safety_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_dequeue_safety_wit_3 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.dll_queue_goal.dequeue_safety_wit_3 (programVariables := programVariables) := by
  sorry

theorem proof_of_dequeue_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.dll_queue_goal.dequeue_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_dequeue_partial_solve_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.dll_queue_goal.dequeue_partial_solve_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_dequeue_partial_solve_wit_3 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.dll_queue_goal.dequeue_partial_solve_wit_3 (programVariables := programVariables) := by
  sorry


end SimpleC.EE.QCP_demos_human.dll_queue_proof_auto
