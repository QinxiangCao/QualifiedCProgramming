import SimpleC.EE.LLM_bench.Engineering.string.strcmp_goal
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.LLM_bench.Engineering.string.strcmp_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic SimpleC.stdlib.string_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩

theorem proof_of_strcmp_safety_wit_5 : SimpleC.EE.LLM_bench.Engineering.string.strcmp_goal.strcmp_safety_wit_5 := by
  right
  intro str1 str2 s1 s2 i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 state hs
  have hb1 := c_string_char_bound str1 i (by assumption) ⟨by assumption, by assumption⟩
  have hb2 := c_string_char_bound str2 i (by assumption) ⟨by assumption, by assumption⟩
  change (_ ≤ (2147483647 : Int)) ∧ ((-2147483648 : Int) ≤ _)
  constructor <;> omega

theorem proof_of_strcmp_safety_wit_6 : SimpleC.EE.LLM_bench.Engineering.string.strcmp_goal.strcmp_safety_wit_6 := by
  right
  intro str1 str2 s1 s2 i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 state hs
  have hb1 := c_string_char_bound str1 i (by assumption) ⟨by assumption, by assumption⟩
  have hb2 := c_string_char_bound str2 i (by assumption) ⟨by assumption, by assumption⟩
  change (_ ≤ (2147483647 : Int)) ∧ ((-2147483648 : Int) ≤ _)
  constructor <;> omega

theorem proof_of_strcmp_entail_wit_1 : SimpleC.EE.LLM_bench.Engineering.string.strcmp_goal.strcmp_entail_wit_1 := by
  right
  intro str1 str2 PreH1 PreH2 PreH3 PreH4 state hs
  have h1 := string_length_nonneg str1
  have h2 := string_length_nonneg str2
  exact ⟨fun k hk => by omega, h2, h1, hs.2⟩

theorem proof_of_strcmp_entail_wit_2 : SimpleC.EE.LLM_bench.Engineering.string.strcmp_goal.strcmp_entail_wit_2 := by
  right
  intro str1 str2 i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 state hs
  have he : Znth i (c_string str1) 0 = Znth i (c_string str2) 0 := by assumption
  have hn : Znth i (c_string str1) 0 ≠ 0 := by assumption
  have hlt1 := c_string_nonzero_index_lt str1 i (by assumption) (by assumption) hn
  have hlt2 := c_string_nonzero_index_lt str2 i (by assumption) (by assumption) (by rw [← he]; exact hn)
  have hle1 : i + 1 ≤ string_length str1 := by omega
  have hle2 : i + 1 ≤ string_length str2 := by omega
  exact ⟨hle2, hle1, hs.2⟩

theorem proof_of_strcmp_return_wit_1 : SimpleC.EE.LLM_bench.Engineering.string.strcmp_goal.strcmp_return_wit_1 := by
  right
  intro str1 str2 i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 state hs
  refine ⟨?_, hs.2⟩
  refine ⟨i, ⟨by assumption, by assumption⟩, by assumption, by assumption, ?_, ?_⟩
  · first | rfl | omega
  · first | exact Or.inl (by assumption) | exact Or.inr (by assumption)

theorem proof_of_strcmp_return_wit_2 : SimpleC.EE.LLM_bench.Engineering.string.strcmp_goal.strcmp_return_wit_2 := by
  right
  intro str1 str2 i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 state hs
  refine ⟨?_, hs.2⟩
  refine ⟨i, ⟨by assumption, by assumption⟩, by assumption, by assumption, ?_, ?_⟩
  · first | rfl | omega
  · first | exact Or.inl (by assumption) | exact Or.inr (by assumption)

theorem proof_of_strncmp_safety_wit_9 : SimpleC.EE.LLM_bench.Engineering.string.strcmp_goal.strncmp_safety_wit_9 := by
  right
  intro str1 str2 s1 s2 n i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 state hs
  have hb1 := c_string_char_bound str1 i (by assumption) ⟨by assumption, by assumption⟩
  have hb2 := c_string_char_bound str2 i (by assumption) ⟨by assumption, by assumption⟩
  change (_ ≤ (2147483647 : Int)) ∧ ((-2147483648 : Int) ≤ _)
  constructor <;> omega

theorem proof_of_strncmp_safety_wit_10 : SimpleC.EE.LLM_bench.Engineering.string.strcmp_goal.strncmp_safety_wit_10 := by
  right
  intro str1 str2 s1 s2 n i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 state hs
  have hb1 := c_string_char_bound str1 i (by assumption) ⟨by assumption, by assumption⟩
  have hb2 := c_string_char_bound str2 i (by assumption) ⟨by assumption, by assumption⟩
  change (_ ≤ (2147483647 : Int)) ∧ ((-2147483648 : Int) ≤ _)
  constructor <;> omega

theorem proof_of_strncmp_entail_wit_1 : SimpleC.EE.LLM_bench.Engineering.string.strcmp_goal.strncmp_entail_wit_1 := by
  right
  intro str1 str2 n PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 state hs
  have h1 := string_length_nonneg str1
  have h2 := string_length_nonneg str2
  exact ⟨fun k hk => by omega, h2, h1, hs.2⟩

theorem proof_of_strncmp_entail_wit_2 : SimpleC.EE.LLM_bench.Engineering.string.strcmp_goal.strncmp_entail_wit_2 := by
  right
  intro str1 str2 n i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 state hs
  have he : Znth i (c_string str1) 0 = Znth i (c_string str2) 0 := by assumption
  have hn : Znth i (c_string str1) 0 ≠ 0 := by assumption
  have hlt1 := c_string_nonzero_index_lt str1 i (by assumption) (by assumption) hn
  have hlt2 := c_string_nonzero_index_lt str2 i (by assumption) (by assumption) (by rw [← he]; exact hn)
  have hle1 : i + 1 ≤ string_length str1 := by omega
  have hle2 : i + 1 ≤ string_length str2 := by omega
  exact ⟨hle2, hle1, hs.2⟩

theorem proof_of_strncmp_return_wit_1 : SimpleC.EE.LLM_bench.Engineering.string.strcmp_goal.strncmp_return_wit_1 := by
  right
  intro str1 str2 n i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 state hs
  refine ⟨?_, hs.2⟩
  refine ⟨i, ⟨by omega, by omega⟩, by assumption, by assumption, by assumption, ?_⟩
  first
  | exact Or.inl ⟨by omega, rfl⟩
  | apply Or.inr
    refine ⟨by omega, ?_, ?_⟩
    · first | rfl | omega
    · first | exact Or.inl (by assumption) | exact Or.inr (by assumption)

theorem proof_of_strncmp_return_wit_2 : SimpleC.EE.LLM_bench.Engineering.string.strcmp_goal.strncmp_return_wit_2 := by
  right
  intro str1 str2 n i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 state hs
  refine ⟨?_, hs.2⟩
  refine ⟨i, ⟨by omega, by omega⟩, by assumption, by assumption, by assumption, ?_⟩
  first
  | exact Or.inl ⟨by omega, rfl⟩
  | apply Or.inr
    refine ⟨by omega, ?_, ?_⟩
    · first | rfl | omega
    · first | exact Or.inl (by assumption) | exact Or.inr (by assumption)

theorem proof_of_strncmp_return_wit_3 : SimpleC.EE.LLM_bench.Engineering.string.strcmp_goal.strncmp_return_wit_3 := by
  right
  intro str1 str2 n i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 state hs
  refine ⟨?_, hs.2⟩
  refine ⟨i, ⟨by omega, by omega⟩, by assumption, by assumption, by assumption, ?_⟩
  first
  | exact Or.inl ⟨by omega, rfl⟩
  | apply Or.inr
    refine ⟨by omega, ?_, ?_⟩
    · first | rfl | omega
    · first | exact Or.inl (by assumption) | exact Or.inr (by assumption)

theorem proof_of_strcmp_safety_wit_4 : SimpleC.EE.LLM_bench.Engineering.string.strcmp_goal.strcmp_safety_wit_4 := by
  unfold SimpleC.EE.LLM_bench.Engineering.string.strcmp_goal.strcmp_safety_wit_4
  intros
  intro state hh
  exact ⟨(show (1 : Int) ≤ 2147483647 by decide), (show -2147483648 ≤ (1 : Int) by decide)⟩

theorem proof_of_strncmp_safety_wit_8 : SimpleC.EE.LLM_bench.Engineering.string.strcmp_goal.strncmp_safety_wit_8 := by
  unfold SimpleC.EE.LLM_bench.Engineering.string.strcmp_goal.strncmp_safety_wit_8
  intros
  intro state hh
  exact ⟨(show (0 : Int) ≤ 2147483647 by decide), (show -2147483648 ≤ (0 : Int) by decide)⟩

end SimpleC.EE.LLM_bench.Engineering.string.strcmp_proof_manual
