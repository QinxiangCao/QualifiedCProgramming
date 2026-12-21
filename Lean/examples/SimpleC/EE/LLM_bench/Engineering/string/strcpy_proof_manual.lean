import SimpleC.EE.LLM_bench.Engineering.string.strcpy_goal
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.LLM_bench.Engineering.string.strcpy_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic SimpleC.stdlib.string_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
private noncomputable abbrev charArray := naive_C_Rules.CharArray

private theorem copied_prefix_succ (xs : List Int) (i : Int)
    (hlo : 0 ≤ i) (hhi : i < string_length xs) :
    sublist 0 i xs ++ [Znth i (c_string xs) 0] = sublist 0 (i+1) xs := by
  rw [c_string_Znth_inside xs i 0 ⟨hlo, hhi⟩,
    sublist_split 0 (i+1) i xs ⟨by omega, hlo⟩ ⟨by omega, by exact (by omega : i+1 ≤ string_length xs)⟩,
    sublist_single 0 i xs ⟨hlo, hhi⟩]

private theorem padding_succ (xs out : List Int) (i : Int)
    (hle : string_length xs ≤ i) (hc : strncpy_content xs i out) :
    strncpy_content xs (i+1) (out ++ [0]) := by
  refine ⟨by have := string_length_nonneg xs; omega, Or.inr ⟨by omega, ?_⟩⟩
  rcases hc.2 with ⟨hi, rfl⟩ | ⟨hi, rfl⟩
  · have he : i = string_length xs := by omega
    rw [he, sublist_self xs (string_length xs) rfl]
    have hn : (string_length xs + 1 - string_length xs).toNat = 1 := by omega
    rw [hn]
    rfl
  · have hn : (i + 1 - string_length xs).toNat = (i - string_length xs).toNat + 1 := by omega
    rw [hn, List.replicate_add, List.append_assoc]
    rfl

theorem proof_of_strcpy_entail_wit_1 : SimpleC.EE.LLM_bench.Engineering.string.strcpy_goal.strcpy_entail_wit_1 := by
  right
  intro src_str PreH1 PreH2 state hs
  exact ⟨string_length_nonneg src_str, rfl, hs.2⟩

theorem proof_of_strcpy_entail_wit_2 : SimpleC.EE.LLM_bench.Engineering.string.strcpy_goal.strcpy_entail_wit_2 := by
  right
  intro src_str i PreH1 PreH2 PreH3 PreH4 PreH5 state hs
  have hi := c_string_nonzero_index_lt src_str i (by assumption) (by assumption) (by assumption)
  have hle : i + 1 ≤ string_length src_str := by omega
  exact ⟨hle, copied_prefix_succ src_str i (by assumption) hi, hs.2⟩

theorem proof_of_strcpy_return_wit_1 : SimpleC.EE.LLM_bench.Engineering.string.strcpy_goal.strcpy_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Engineering.string.strcpy_goal.strcpy_return_wit_1
  right
  intro src_str dest i PreH1 PreH2 PreH3 PreH4 PreH5
  have he := c_string_zero_index_eq_length src_str i (by assumption) (by assumption) (by assumption) (by assumption)
  subst i
  rw [sublist_self src_str (string_length src_str) rfl]
  sep_apply (charArray.undef_seg_empty dest (string_length src_str + 1)).1
  entailer!

theorem proof_of_strncpy_entail_wit_1 : SimpleC.EE.LLM_bench.Engineering.string.strcpy_goal.strncpy_entail_wit_1 := by
  right
  intro src_str n PreH1 PreH2 PreH3 state hs
  exact ⟨string_length_nonneg src_str, rfl, hs.2⟩

theorem proof_of_strncpy_entail_wit_2 : SimpleC.EE.LLM_bench.Engineering.string.strcpy_goal.strncpy_entail_wit_2 := by
  right
  intro src_str n i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 state hs
  have hi := c_string_nonzero_index_lt src_str i (by assumption) (by assumption) (by assumption)
  have hle : i + 1 ≤ string_length src_str := by omega
  exact ⟨hle, copied_prefix_succ src_str i (by assumption) hi, hs.2⟩

theorem proof_of_strncpy_entail_wit_3_1 : SimpleC.EE.LLM_bench.Engineering.string.strcpy_goal.strncpy_entail_wit_3_1 := by
  right
  intro src_str n i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 state hs
  exact ⟨⟨by assumption, Or.inl ⟨by assumption, rfl⟩⟩, hs.2⟩

theorem proof_of_strncpy_entail_wit_3_2 : SimpleC.EE.LLM_bench.Engineering.string.strcpy_goal.strncpy_entail_wit_3_2 := by
  right
  intro src_str n i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 state hs
  have he := c_string_zero_index_eq_length src_str i (by assumption) (by assumption) (by assumption) (by assumption)
  exact ⟨fun _ => by omega, ⟨by assumption, Or.inl ⟨by assumption, rfl⟩⟩, hs.2⟩

theorem proof_of_strncpy_entail_wit_4 : SimpleC.EE.LLM_bench.Engineering.string.strcpy_goal.strncpy_entail_wit_4 := by
  right
  intro src_str n out i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 state hs
  exact ⟨padding_succ src_str out i (PreH8 PreH1) PreH7, hs.2⟩

theorem proof_of_strncpy_return_wit_1 : SimpleC.EE.LLM_bench.Engineering.string.strcpy_goal.strncpy_return_wit_1 := by
  right
  intro src_str dest n out i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 state hs
  have he : i = n := by omega
  subst i
  exact ⟨out, PreH7, hs⟩

theorem proof_of_strcpy_safety_wit_5 : SimpleC.EE.LLM_bench.Engineering.string.strcpy_goal.strcpy_safety_wit_5 := by
  unfold SimpleC.EE.LLM_bench.Engineering.string.strcpy_goal.strcpy_safety_wit_5
  intros
  intro state hh
  exact ⟨(show (0 : Int) ≤ 2147483647 by decide), (show -2147483648 ≤ (0 : Int) by decide)⟩

end SimpleC.EE.LLM_bench.Engineering.string.strcpy_proof_manual
