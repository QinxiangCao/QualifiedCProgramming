import SimpleC.EE.LLM_bench.Engineering.string.memchr_goal
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.LLM_bench.Engineering.string.memchr_proof_manual
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic SimpleC.stdlib.string_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩

private theorem prefix_neq_extend (xs : List Int) (c i : Int)
    (hp : ∀ k, 0 ≤ k ∧ k < i → Znth k xs 0 ≠ c)
    (hi : Znth i xs 0 ≠ c) : ∀ k, 0 ≤ k ∧ k < i + 1 → Znth k xs 0 ≠ c := by
  intro k hk
  by_cases he : k = i
  · subst k; exact hi
  · apply hp k
    omega

theorem proof_of_memchr_entail_wit_1 : SimpleC.EE.LLM_bench.Engineering.string.memchr_goal.memchr_entail_wit_1 := by
  right
  intro bytes c n PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 state hs
  exact ⟨fun k hk => by omega, hs.2⟩

theorem proof_of_memchr_entail_wit_2 : SimpleC.EE.LLM_bench.Engineering.string.memchr_goal.memchr_entail_wit_2 := by
  intro bytes s c n i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 state hs
  exact ⟨PreH3, PreH4, PreH5, PreH6, PreH7, PreH8, (by change 0 ≤ i + 1; omega), (by change i + 1 ≤ n; omega),
    prefix_neq_extend bytes c i PreH11 PreH1, hs⟩

theorem proof_of_memchr_return_wit_1 : SimpleC.EE.LLM_bench.Engineering.string.memchr_goal.memchr_return_wit_1 := by
  right
  intro bytes s c n i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 state hs
  refine ⟨Or.inr ⟨?_, rfl⟩, hs.2⟩
  intro k hk
  have hk' : 0 ≤ k ∧ k < i := by omega
  exact (by assumption : ∀ k, 0 ≤ k ∧ k < i → Znth k bytes 0 ≠ c) k hk'

theorem proof_of_memchr_return_wit_2 : SimpleC.EE.LLM_bench.Engineering.string.memchr_goal.memchr_return_wit_2 := by
  right
  intro bytes s c n i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 state hs
  refine ⟨Or.inl ⟨i, ⟨by omega, by omega⟩, by assumption, by assumption, ?_⟩, hs.2⟩
  simp only [CNotationSig.sizeof_char, Int.mul_one]

end SimpleC.EE.LLM_bench.Engineering.string.memchr_proof_manual
