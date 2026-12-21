import SimpleC.EE.QCP_demos_human.functional_queue_goal

set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_human.functional_queue_proof_auto

open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion

local instance : SacContext := SimpleC.EE.QCP_demos_human.functional_queue_goal.functional_queue_goalSacContext
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

theorem proof_of_push_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.functional_queue_goal.push_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_push_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.functional_queue_goal.push_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_pop_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.functional_queue_goal.pop_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_pop_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.functional_queue_goal.pop_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_pop_partial_solve_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.functional_queue_goal.pop_partial_solve_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_enqueue_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.functional_queue_goal.enqueue_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_enqueue_partial_solve_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.functional_queue_goal.enqueue_partial_solve_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_dequeue_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.functional_queue_goal.dequeue_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_dequeue_safety_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.functional_queue_goal.dequeue_safety_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_dequeue_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.functional_queue_goal.dequeue_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_dequeue_partial_solve_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.functional_queue_goal.dequeue_partial_solve_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_dequeue_partial_solve_wit_3 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.functional_queue_goal.dequeue_partial_solve_wit_3 (programVariables := programVariables) := by
  sorry

theorem proof_of_dequeue_partial_solve_wit_4 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.functional_queue_goal.dequeue_partial_solve_wit_4 (programVariables := programVariables) := by
  sorry

theorem proof_of_dequeue_partial_solve_wit_5 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.functional_queue_goal.dequeue_partial_solve_wit_5 (programVariables := programVariables) := by
  sorry

theorem proof_of_dequeue_partial_solve_wit_6 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.functional_queue_goal.dequeue_partial_solve_wit_6 (programVariables := programVariables) := by
  sorry

theorem proof_of_dequeue_which_implies_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.functional_queue_goal.dequeue_which_implies_wit_2 (programVariables := programVariables) := by
  sorry


end SimpleC.EE.QCP_demos_human.functional_queue_proof_auto
