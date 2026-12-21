import SimpleC.EE.LLM_bench.Engineering.string.search_goal
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.LLM_bench.Engineering.string.search_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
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

theorem proof_of_memchr_entail_wit_1 : SimpleC.EE.LLM_bench.Engineering.string.search_goal.memchr_entail_wit_1 := by
  right
  intro bytes c n PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 state hs
  exact ⟨fun k hk => by omega, hs.2⟩

theorem proof_of_memchr_entail_wit_2 : SimpleC.EE.LLM_bench.Engineering.string.search_goal.memchr_entail_wit_2 := by
  LLM_pre_process (omega)
  split_pure_spatial
  · cancel
  · split_pures <;> dump_pre_spatial <;> first
      | assumption
      | omega
      | exact prefix_neq_extend bytes c i (by assumption) (by assumption)

theorem proof_of_memchr_return_wit_1 : SimpleC.EE.LLM_bench.Engineering.string.search_goal.memchr_return_wit_1 := by
  right
  intro bytes s c n i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 state hs
  refine ⟨Or.inr ⟨?_, rfl⟩, hs.2⟩
  intro k hk
  have hk' : 0 ≤ k ∧ k < i := by omega
  exact (by assumption : ∀ k, 0 ≤ k ∧ k < i → Znth k bytes 0 ≠ c) k hk'

theorem proof_of_memchr_return_wit_2 : SimpleC.EE.LLM_bench.Engineering.string.search_goal.memchr_return_wit_2 := by
  right
  intro bytes s c n i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 state hs
  refine ⟨Or.inl ⟨i, ⟨by omega, by omega⟩, by assumption, by assumption, ?_⟩, hs.2⟩
  simp only [sizeof_char, Int.mul_one]

theorem proof_of_strchr_entail_wit_1 : SimpleC.EE.LLM_bench.Engineering.string.search_goal.strchr_entail_wit_1 := by
  right
  intro str c PreH1 PreH2 PreH3 PreH4 state hs
  exact ⟨fun k hk => by omega, string_length_nonneg str, hs.2⟩

theorem proof_of_strchr_entail_wit_2 : SimpleC.EE.LLM_bench.Engineering.string.search_goal.strchr_entail_wit_2 := by
  right
  intro str c i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 state hs
  have hi := c_string_nonzero_index_lt str i (by assumption) (by assumption) (by assumption)
  have hle : i + 1 ≤ string_length str := by omega
  have hn : Znth i (c_string str) 0 ≠ c := by assumption
  rw [c_string_Znth_inside str i 0 ⟨by assumption, hi⟩] at hn
  exact ⟨prefix_neq_extend str c i (by assumption) hn, hle, hs.2⟩

theorem proof_of_strchr_return_wit_1 : SimpleC.EE.LLM_bench.Engineering.string.search_goal.strchr_return_wit_1 := by
  right
  intro str s c i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 state hs
  have he := c_string_zero_index_eq_length str i (by assumption) (by assumption) (by assumption) (by assumption)
  refine ⟨Or.inr ⟨?_, ?_⟩, hs.2⟩
  · intro k hk
    have hk' : 0 ≤ k ∧ k < i := by omega
    have hp := (by assumption : ∀ k, 0 ≤ k ∧ k < i → Znth k str 0 ≠ c) k hk'
    first | exact hp | simpa only [show c = 0 by assumption] using hp
  · exact Or.inr ⟨by assumption, rfl⟩

theorem proof_of_strchr_return_wit_2 : SimpleC.EE.LLM_bench.Engineering.string.search_goal.strchr_return_wit_2 := by
  right
  intro str s c i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 state hs
  have he := c_string_zero_index_eq_length str i (by assumption) (by assumption) (by assumption) (by assumption)
  refine ⟨Or.inr ⟨?_, ?_⟩, hs.2⟩
  · intro k hk
    have hk' : 0 ≤ k ∧ k < i := by omega
    have hp := (by assumption : ∀ k, 0 ≤ k ∧ k < i → Znth k str 0 ≠ c) k hk'
    first | exact hp | simpa only [show c = 0 by assumption] using hp
  · apply Or.inl
    refine ⟨by first | assumption | rfl, ?_⟩
    simp only [sizeof_char, Int.mul_one]
    omega

theorem proof_of_strchr_return_wit_3 : SimpleC.EE.LLM_bench.Engineering.string.search_goal.strchr_return_wit_3 := by
  right
  intro str s c i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 state hs
  have hi := c_string_nonzero_index_lt str i (by assumption) (by assumption) (by assumption)
  have he : Znth i (c_string str) 0 = c := by assumption
  rw [c_string_Znth_inside str i 0 ⟨by assumption, hi⟩] at he
  refine ⟨Or.inl ⟨i, ⟨by assumption, hi⟩, he, by assumption, ?_⟩, hs.2⟩
  simp only [sizeof_char, Int.mul_one]

theorem proof_of_strchr_safety_wit_6 : SimpleC.EE.LLM_bench.Engineering.string.search_goal.strchr_safety_wit_6 := by
  intro str s c i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9
  split_pures <;> dump_pre_spatial <;> decide

end SimpleC.EE.LLM_bench.Engineering.string.search_proof_manual
