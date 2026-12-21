import SimpleC.EE.QCP_demos_LLM.generated.chars_goal

set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_LLM.generated.chars_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]

open AUXLib
open SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000


theorem proof_of_chars_initialize_entail_wit_1_split_goal_1 : SimpleC.EE.QCP_demos_LLM.generated.chars_goal.chars_initialize_entail_wit_1_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)

theorem proof_of_chars_initialize_entail_wit_2_split_goal_1 : SimpleC.EE.QCP_demos_LLM.generated.chars_goal.chars_initialize_entail_wit_2_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  have h := (SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.repeat_Z_tail m i (by omega)).symm
  first | exact h | entailer_with (exact h)

theorem proof_of_chars_initialize_return_wit_1_split_goal_spatial : SimpleC.EE.QCP_demos_LLM.generated.chars_goal.chars_initialize_return_wit_1_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  have hi : i = n := by omega
  subst i
  cancel


theorem proof_of_chars_initialize_entail_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.chars_goal.chars_initialize_entail_wit_1 := by
  right
  LLM_pre_process (first | omega | int_auto)

theorem proof_of_chars_initialize_entail_wit_2 : SimpleC.EE.QCP_demos_LLM.generated.chars_goal.chars_initialize_entail_wit_2 := by
  right
  LLM_pre_process (first | omega | int_auto)
  have h := (SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.repeat_Z_tail m i (by omega)).symm
  first | exact h | entailer_with (exact h)

theorem proof_of_chars_initialize_return_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.chars_goal.chars_initialize_return_wit_1 := by
  exact Or.inr proof_of_chars_initialize_return_wit_1_split_goal_spatial


end SimpleC.EE.QCP_demos_LLM.generated.chars_proof_manual
