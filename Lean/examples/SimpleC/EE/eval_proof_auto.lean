import SimpleC.Verification.VCPrelude
import SimpleC.EE.eval_goal

set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false

namespace SimpleC.EE.eval_proof_auto

open AUXLib
open SimpleC.EE
open SimpleC.EE.eval_goal
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC

local instance eval_proof_autoSacContext : SacContext := ⟨naive_C_Rules⟩

variable [SimpleC.SL.CNotation.CEnv]

theorem proof_of_eval_safety_wit_1 : eval_safety_wit_1 := by
  pre_process

theorem proof_of_eval_safety_wit_2 : eval_safety_wit_2 := by
  pre_process

theorem proof_of_eval_safety_wit_3 : eval_safety_wit_3 := by
  pre_process

theorem proof_of_eval_safety_wit_4 : eval_safety_wit_4 := by
  pre_process

theorem proof_of_eval_safety_wit_5 : eval_safety_wit_5 := by
  pre_process

theorem proof_of_eval_safety_wit_6 : eval_safety_wit_6 := by
  pre_process

theorem proof_of_eval_safety_wit_7 : eval_safety_wit_7 := by
  pre_process

theorem proof_of_eval_safety_wit_8 : eval_safety_wit_8 := by
  pre_process

theorem proof_of_eval_safety_wit_9 : eval_safety_wit_9 := by
  pre_process

theorem proof_of_eval_safety_wit_10 : eval_safety_wit_10 := by
  pre_process

theorem proof_of_eval_safety_wit_11 : eval_safety_wit_11 := by
  pre_process

theorem proof_of_eval_safety_wit_12 : eval_safety_wit_12 := by
  pre_process

theorem proof_of_eval_safety_wit_14 : eval_safety_wit_14 := by
  pre_process

theorem proof_of_eval_safety_wit_16 : eval_safety_wit_16 := by
  pre_process

theorem proof_of_eval_safety_wit_18 : eval_safety_wit_18 := by
  pre_process

theorem proof_of_eval_safety_wit_20 : eval_safety_wit_20 := by
  pre_process

theorem proof_of_eval_safety_wit_22 : eval_safety_wit_22 := by
  pre_process

theorem proof_of_eval_safety_wit_23 : eval_safety_wit_23 := by
  pre_process

theorem proof_of_eval_safety_wit_24 : eval_safety_wit_24 := by
  pre_process

theorem proof_of_eval_safety_wit_25 : eval_safety_wit_25 := by
  pre_process

theorem proof_of_eval_safety_wit_26 : eval_safety_wit_26 := by
  pre_process

theorem proof_of_eval_safety_wit_27 : eval_safety_wit_27 := by
  pre_process

theorem proof_of_eval_safety_wit_29 : eval_safety_wit_29 := by
  pre_process

theorem proof_of_eval_safety_wit_30 : eval_safety_wit_30 := by
  pre_process

theorem proof_of_eval_partial_solve_wit_1 : eval_partial_solve_wit_1 := by
  pre_process
  sep_apply (naive_C_Rules.IntArray.full_split_to_missing_i var_value_pre n 100 l (0 : Int))
  all_goals try (constructor <;> omega)
  entailer!

theorem proof_of_eval_partial_solve_wit_2 : eval_partial_solve_wit_2 := by
  intro _
  pre_process
  subst e0
  have hsafe := safe_eval_bin_left op e1 e2 l (by assumption)
  entailer!

theorem proof_of_eval_partial_solve_wit_3 : eval_partial_solve_wit_3 := by
  intro _
  pre_process
  subst e0
  have hsafe := safe_eval_bin_right op e1 e2 l (by assumption)
  entailer!

theorem proof_of_eval_partial_solve_wit_4 : eval_partial_solve_wit_4 := by
  intro _
  pre_process
  subst e0
  have hsafe := safe_eval_bin_left op e1 e2 l (by assumption)
  entailer!

theorem proof_of_eval_partial_solve_wit_5 : eval_partial_solve_wit_5 := by
  intro _
  pre_process
  subst e0
  have hsafe := safe_eval_bin_right op e1 e2 l (by assumption)
  entailer!

theorem proof_of_eval_partial_solve_wit_6 : eval_partial_solve_wit_6 := by
  intro _
  pre_process
  subst e0
  have hsafe := safe_eval_bin_left op e1 e2 l (by assumption)
  entailer!

theorem proof_of_eval_partial_solve_wit_7 : eval_partial_solve_wit_7 := by
  intro _
  pre_process
  subst e0
  have hsafe := safe_eval_bin_right op e1 e2 l (by assumption)
  entailer!

theorem proof_of_eval_partial_solve_wit_8 : eval_partial_solve_wit_8 := by
  intro _
  pre_process
  subst e0
  have hsafe := safe_eval_un_arg op e1 l (by assumption)
  entailer!

theorem proof_of_eval_partial_solve_wit_9 : eval_partial_solve_wit_9 := by
  intro _
  pre_process
  subst e0
  have hsafe := safe_eval_un_arg op e1 l (by assumption)
  entailer!

end SimpleC.EE.eval_proof_auto
