import SimpleC.EE.LLM_bench.Engineering.string.strlen_goal

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false
namespace SimpleC.EE.LLM_bench.Engineering.string.strlen_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic SimpleC.stdlib.string_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩

theorem proof_of_strlen_entail_wit_1 : SimpleC.EE.LLM_bench.Engineering.string.strlen_goal.strlen_entail_wit_1 := by
  right
  intro str PreH1 PreH2 state hs
  exact ⟨fun k hk => by omega, string_length_nonneg str, hs.2⟩

theorem proof_of_strlen_entail_wit_2 : SimpleC.EE.LLM_bench.Engineering.string.strlen_goal.strlen_entail_wit_2 := by
  right
  intro str i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 state hs
  have hi := c_string_nonzero_index_lt str i PreH4 PreH5 PreH1
  have hle : i + 1 ≤ string_length str := by omega
  have hnext : ∀ k : Int, 0 ≤ k ∧ k < i + 1 → Znth k str 0 ≠ 0 := by
    intro k hk
    by_cases he : k = i
    · subst k
      rw [c_string_Znth_inside str i 0 ⟨PreH4, hi⟩] at PreH1
      exact PreH1
    · exact PreH6 k (by omega)
  exact ⟨hnext, hle, hs.2⟩

theorem proof_of_strlen_return_wit_1 : SimpleC.EE.LLM_bench.Engineering.string.strlen_goal.strlen_return_wit_1 := by
  right
  intro str i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 state hs
  have he := c_string_zero_index_eq_length str i PreH2 PreH4 PreH5 PreH1
  exact ⟨he, hs.2⟩

theorem proof_of_strlen_safety_wit_4 : SimpleC.EE.LLM_bench.Engineering.string.strlen_goal.strlen_safety_wit_4 := by
  unfold SimpleC.EE.LLM_bench.Engineering.string.strlen_goal.strlen_safety_wit_4
  intros
  intro state hh
  exact ⟨(show (1 : Int) ≤ 2147483647 by decide), (show -2147483648 ≤ (1 : Int) by decide)⟩

end SimpleC.EE.LLM_bench.Engineering.string.strlen_proof_manual
