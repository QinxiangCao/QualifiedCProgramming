import SimpleC.EE.QCP_demos_human.poly_sll_goal

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.QCP_demos_human.poly_sll_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
open SimpleC.EE.QCP_demos_LLM.poly_sll_lib



theorem proof_of_reverse_entail_wit_2_split_goal_1 : SimpleC.EE.QCP_demos_human.poly_sll_goal.reverse_entail_wit_2_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  rw [PreH2, PreH1]
  simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

theorem proof_of_reverse_return_wit_1_split_goal_1 : SimpleC.EE.QCP_demos_human.poly_sll_goal.reverse_return_wit_1_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := poly_sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero storeA v l2 (by simpa [NULL] using PreH2))
  pureIntros
  subst l2
  simp only [List.append_nil] at PreH1
  subst l
  simp only [List.reverse_reverse]
  entailer!

theorem proof_of_reverse_return_wit_1_split_goal_spatial : SimpleC.EE.QCP_demos_human.poly_sll_goal.reverse_return_wit_1_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := poly_sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero storeA v l2 (by simpa [NULL] using PreH2))
  entailer!

theorem proof_of_reverse_entail_wit_2 : SimpleC.EE.QCP_demos_human.poly_sll_goal.reverse_entail_wit_2 := by
  right
  intro A l l2 v x xs l1 PreH1 PreH2 PreH3 state hs
  repeat' first
    | exact proof_of_reverse_entail_wit_2_split_goal_1 A l l2 v x xs l1 PreH1 PreH2 PreH3 state hs
    | exact (proof_of_reverse_entail_wit_2_split_goal_1 A l l2 v x xs l1 PreH1 PreH2 PreH3 state hs).2
    | exact proof_of_reverse_entail_wit_2_split_goal_1 A l l2 v x xs l1 PreH1 PreH2 PreH3
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_reverse_return_wit_1 : SimpleC.EE.QCP_demos_human.poly_sll_goal.reverse_return_wit_1 := by
  right
  intro A storeA l l1 l2 v PreH1 PreH2 state hs
  repeat' first
    | exact proof_of_reverse_return_wit_1_split_goal_1 A storeA l l1 l2 v PreH1 PreH2 state hs
    | exact (proof_of_reverse_return_wit_1_split_goal_1 A storeA l l1 l2 v PreH1 PreH2 state hs).2
    | exact proof_of_reverse_return_wit_1_split_goal_1 A storeA l l1 l2 v PreH1 PreH2
    | exact proof_of_reverse_return_wit_1_split_goal_spatial A storeA l l1 l2 v PreH1 PreH2 state hs
    | exact (proof_of_reverse_return_wit_1_split_goal_spatial A storeA l l1 l2 v PreH1 PreH2 state hs).2
    | exact proof_of_reverse_return_wit_1_split_goal_spatial A storeA l l1 l2 v PreH1 PreH2
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_reverse_entail_wit_1 : SimpleC.EE.QCP_demos_human.poly_sll_goal.reverse_entail_wit_1 := by
  pre_process
  Exists ([] : List A_2) l
  simp only [sll]
  entailer!

end SimpleC.EE.QCP_demos_human.poly_sll_proof_manual
