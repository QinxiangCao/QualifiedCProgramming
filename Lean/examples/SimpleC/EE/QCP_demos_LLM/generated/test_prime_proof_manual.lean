import SimpleC.EE.QCP_demos_LLM.generated.test_prime_goal
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.QCP_demos_LLM.generated.test_prime_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
open SimpleC.EE.QCP_demos_LLM.simple_arith.test_prime_lib


theorem proof_of_test_prime_entail_wit_1_split_goal_1 : SimpleC.EE.QCP_demos_LLM.generated.test_prime_goal.test_prime_entail_wit_1_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  apply no_factor_between_empty
  omega

theorem proof_of_test_prime_entail_wit_2_split_goal_1 : SimpleC.EE.QCP_demos_LLM.generated.test_prime_goal.test_prime_entail_wit_2_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  apply no_factor_between_snoc <;> first | assumption | omega

theorem proof_of_test_prime_return_wit_1_split_goal_1 : SimpleC.EE.QCP_demos_LLM.generated.test_prime_goal.test_prime_return_wit_1_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  have hd : d = x := by omega
  subst d
  apply prime_of_no_factor_from_2 <;> assumption

theorem proof_of_test_prime_return_wit_2_split_goal_1 : SimpleC.EE.QCP_demos_LLM.generated.test_prime_goal.test_prime_return_wit_2_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  apply not_prime_of_mod_factor x d <;> first | assumption | omega | nia

theorem proof_of_test_prime_return_wit_3_split_goal_1 : SimpleC.EE.QCP_demos_LLM.generated.test_prime_goal.test_prime_return_wit_3_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  apply not_prime_lt_2
  omega

theorem proof_of_test_prime_sqrt_entail_wit_1_split_goal_1 : SimpleC.EE.QCP_demos_LLM.generated.test_prime_goal.test_prime_sqrt_entail_wit_1_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  apply no_factor_between_empty
  omega

theorem proof_of_test_prime_sqrt_entail_wit_2_split_goal_1 : SimpleC.EE.QCP_demos_LLM.generated.test_prime_goal.test_prime_sqrt_entail_wit_2_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  apply no_factor_between_snoc <;> first | assumption | omega

theorem proof_of_test_prime_sqrt_return_wit_1_split_goal_1 : SimpleC.EE.QCP_demos_LLM.generated.test_prime_goal.test_prime_sqrt_return_wit_1_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  apply prime_of_no_factor_before_square x d <;> first | assumption | omega | nia

theorem proof_of_test_prime_sqrt_return_wit_2_split_goal_1 : SimpleC.EE.QCP_demos_LLM.generated.test_prime_goal.test_prime_sqrt_return_wit_2_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  apply not_prime_of_mod_factor x d <;> first | assumption | omega | nia

theorem proof_of_test_prime_sqrt_return_wit_3_split_goal_1 : SimpleC.EE.QCP_demos_LLM.generated.test_prime_goal.test_prime_sqrt_return_wit_3_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  apply not_prime_lt_2
  omega

theorem proof_of_test_prime_entail_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.test_prime_goal.test_prime_entail_wit_1 := by
  right
  intro x PreH1 PreH2 PreH3 state hs
  repeat' first
    | exact proof_of_test_prime_entail_wit_1_split_goal_1 x PreH1 PreH2 PreH3 state hs
    | exact (proof_of_test_prime_entail_wit_1_split_goal_1 x PreH1 PreH2 PreH3 state hs).2
    | exact proof_of_test_prime_entail_wit_1_split_goal_1 x PreH1 PreH2 PreH3
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_test_prime_entail_wit_2 : SimpleC.EE.QCP_demos_LLM.generated.test_prime_goal.test_prime_entail_wit_2 := by
  right
  intro x d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 state hs
  repeat' first
    | exact proof_of_test_prime_entail_wit_2_split_goal_1 x d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 state hs
    | exact (proof_of_test_prime_entail_wit_2_split_goal_1 x d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 state hs).2
    | exact proof_of_test_prime_entail_wit_2_split_goal_1 x d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_test_prime_return_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.test_prime_goal.test_prime_return_wit_1 := by
  right
  intro x d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 state hs
  repeat' first
    | exact proof_of_test_prime_return_wit_1_split_goal_1 x d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 state hs
    | exact (proof_of_test_prime_return_wit_1_split_goal_1 x d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 state hs).2
    | exact proof_of_test_prime_return_wit_1_split_goal_1 x d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_test_prime_return_wit_2 : SimpleC.EE.QCP_demos_LLM.generated.test_prime_goal.test_prime_return_wit_2 := by
  right
  intro x d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 state hs
  repeat' first
    | exact proof_of_test_prime_return_wit_2_split_goal_1 x d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 state hs
    | exact (proof_of_test_prime_return_wit_2_split_goal_1 x d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 state hs).2
    | exact proof_of_test_prime_return_wit_2_split_goal_1 x d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_test_prime_return_wit_3 : SimpleC.EE.QCP_demos_LLM.generated.test_prime_goal.test_prime_return_wit_3 := by
  right
  intro x PreH1 PreH2 PreH3 state hs
  repeat' first
    | exact proof_of_test_prime_return_wit_3_split_goal_1 x PreH1 PreH2 PreH3 state hs
    | exact (proof_of_test_prime_return_wit_3_split_goal_1 x PreH1 PreH2 PreH3 state hs).2
    | exact proof_of_test_prime_return_wit_3_split_goal_1 x PreH1 PreH2 PreH3
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_test_prime_sqrt_entail_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.test_prime_goal.test_prime_sqrt_entail_wit_1 := by
  right
  intro x PreH1 PreH2 PreH3 state hs
  repeat' first
    | exact proof_of_test_prime_sqrt_entail_wit_1_split_goal_1 x PreH1 PreH2 PreH3 state hs
    | exact (proof_of_test_prime_sqrt_entail_wit_1_split_goal_1 x PreH1 PreH2 PreH3 state hs).2
    | exact proof_of_test_prime_sqrt_entail_wit_1_split_goal_1 x PreH1 PreH2 PreH3
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_test_prime_sqrt_entail_wit_2 : SimpleC.EE.QCP_demos_LLM.generated.test_prime_goal.test_prime_sqrt_entail_wit_2 := by
  right
  intro x d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 state hs
  repeat' first
    | exact proof_of_test_prime_sqrt_entail_wit_2_split_goal_1 x d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 state hs
    | exact (proof_of_test_prime_sqrt_entail_wit_2_split_goal_1 x d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 state hs).2
    | exact proof_of_test_prime_sqrt_entail_wit_2_split_goal_1 x d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_test_prime_sqrt_return_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.test_prime_goal.test_prime_sqrt_return_wit_1 := by
  right
  intro x d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 state hs
  repeat' first
    | exact proof_of_test_prime_sqrt_return_wit_1_split_goal_1 x d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 state hs
    | exact (proof_of_test_prime_sqrt_return_wit_1_split_goal_1 x d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 state hs).2
    | exact proof_of_test_prime_sqrt_return_wit_1_split_goal_1 x d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_test_prime_sqrt_return_wit_2 : SimpleC.EE.QCP_demos_LLM.generated.test_prime_goal.test_prime_sqrt_return_wit_2 := by
  right
  intro x d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 state hs
  repeat' first
    | exact proof_of_test_prime_sqrt_return_wit_2_split_goal_1 x d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 state hs
    | exact (proof_of_test_prime_sqrt_return_wit_2_split_goal_1 x d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 state hs).2
    | exact proof_of_test_prime_sqrt_return_wit_2_split_goal_1 x d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_test_prime_sqrt_return_wit_3 : SimpleC.EE.QCP_demos_LLM.generated.test_prime_goal.test_prime_sqrt_return_wit_3 := by
  right
  intro x PreH1 PreH2 PreH3 state hs
  repeat' first
    | exact proof_of_test_prime_sqrt_return_wit_3_split_goal_1 x PreH1 PreH2 PreH3 state hs
    | exact (proof_of_test_prime_sqrt_return_wit_3_split_goal_1 x PreH1 PreH2 PreH3 state hs).2
    | exact proof_of_test_prime_sqrt_return_wit_3_split_goal_1 x PreH1 PreH2 PreH3
    | exact hs
    | exact hs.2
    | constructor

end SimpleC.EE.QCP_demos_LLM.generated.test_prime_proof_manual
