import SimpleC.EE.LLM_bench.Algorithms.subarray_sum_less_than_k.subarray_sum_less_than_k_goal

set_option linter.unusedVariables false
namespace SimpleC.EE.LLM_bench.Algorithms.subarray_sum_less_than_k.subarray_sum_less_than_k_proof_manual
open AUXLib SimpleC.EE.LLM_bench.Algorithms.subarray_sum_less_than_k.subarray_sum_less_than_k_goal SimpleC.EE.LLM_bench.Algorithms.subarray_sum_less_than_k.subarray_sum_less_than_k_lib
open SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
private noncomputable abbrev intArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).IntArray

theorem proof_of_subarray_sum_less_than_k_safety_wit_7 : subarray_sum_less_than_k_safety_wit_7 := by
  unfold subarray_sum_less_than_k_safety_wit_7
  left
  intro xs a n k left right total count PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16
  have hv := PreH7 right ⟨by omega, by omega⟩
  entailer!
  all_goals unfold INT_MIN INT_MAX; omega

theorem proof_of_subarray_sum_less_than_k_safety_wit_8 : subarray_sum_less_than_k_safety_wit_8 := by
  unfold subarray_sum_less_than_k_safety_wit_8
  left
  intro xs a n k right left total count PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18
  have hv := PreH8 left ⟨by omega, by omega⟩
  entailer!
  all_goals unfold INT_MIN INT_MAX; omega

theorem proof_of_subarray_sum_less_than_k_entail_wit_1 : subarray_sum_less_than_k_entail_wit_1 := by
  unfold subarray_sum_less_than_k_entail_wit_1
  left
  intro xs a n k PreH1 PreH2 PreH3 PreH4 PreH5 PreH6
  prop_apply (intArray.full_Zlength a n xs)
  Intros_p hlen
  have hb : SSKBounds xs := fun i hi => PreH6 i ⟨hi.1, by omega⟩
  have hw := window_init xs k
  have hz : 0 = subarray_sum_count (sublist 0 0 xs) k := by
    rw [Zsublist_nil xs 0 0 (by omega)]
    rfl
  split_pure_spatial
  · cancel
  · split_pures <;> dump_pre_spatial
    all_goals first | assumption | omega

theorem proof_of_subarray_sum_less_than_k_entail_wit_2 : subarray_sum_less_than_k_entail_wit_2 := by
  unfold subarray_sum_less_than_k_entail_wit_2
  left
  intro xs a n k left right total count PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16
  have hv := PreH7 right ⟨by omega, by omega⟩
  have hw := window_push xs k left right total PreH7 ⟨PreH8,PreH9⟩ (by omega) PreH16
  split_pure_spatial
  · cancel
  · split_pures <;> dump_pre_spatial
    all_goals first | assumption | omega

theorem proof_of_subarray_sum_less_than_k_entail_wit_3 : subarray_sum_less_than_k_entail_wit_3 := by
  unfold subarray_sum_less_than_k_entail_wit_3
  left
  intro xs a n k right left total count PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18
  have hv := PreH8 left ⟨by omega, by omega⟩
  have hw := window_pop xs k left (right+1) total ⟨PreH11, by omega⟩ (by omega) PreH18 PreH1
  have hn := window_nonneg xs (left+1) (right+1) PreH8 ⟨by omega, by omega⟩ (by omega)
  have he := hw.1
  split_pure_spatial
  · cancel
  · split_pures <;> dump_pre_spatial
    all_goals first | assumption | omega

theorem proof_of_subarray_sum_less_than_k_entail_wit_4_1 : subarray_sum_less_than_k_entail_wit_4_1 := by
  unfold subarray_sum_less_than_k_entail_wit_4_1
  left
  intro xs a n k right left total count PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17
  have hl : left = right+1 := by omega
  have ht : total = 0 := by
    have he := PreH17.1
    rw [hl, window_empty] at he
    exact he
  have hc := window_count_increment xs k left right total PreH7 ⟨PreH8, by omega⟩ ⟨PreH10,PreH11⟩ PreH17 (by omega)
  split_pure_spatial
  · cancel
  · split_pures <;> dump_pre_spatial
    all_goals first | assumption | omega | nlinarith

theorem proof_of_subarray_sum_less_than_k_entail_wit_4_2 : subarray_sum_less_than_k_entail_wit_4_2 := by
  unfold subarray_sum_less_than_k_entail_wit_4_2
  left
  intro xs a n k right left total count PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18
  have hc := window_count_increment xs k left right total PreH8 ⟨PreH9, by omega⟩ ⟨PreH11,PreH12⟩ PreH18 PreH1
  split_pure_spatial
  · cancel
  · split_pures <;> dump_pre_spatial
    all_goals first | assumption | omega | nlinarith

theorem proof_of_subarray_sum_less_than_k_return_wit_1 : subarray_sum_less_than_k_return_wit_1 := by
  unfold subarray_sum_less_than_k_return_wit_1
  left
  intro xs a n k left right total count PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16
  have hr : right = Zlength xs := by omega
  have hc : count = subarray_sum_count xs k := by
    rw [hr, sublist_self _ _ rfl] at PreH15
    exact PreH15
  split_pure_spatial
  · cancel
  · dump_pre_spatial; exact hc

theorem proof_of_subarray_sum_less_than_k_return_wit_2 : subarray_sum_less_than_k_return_wit_2 := by
  unfold subarray_sum_less_than_k_return_wit_2
  left
  intro xs a n k PreH1 PreH2 PreH3 PreH4 PreH5 PreH6
  prop_apply (intArray.full_Zlength a n xs)
  Intros_p hlen
  have hp : Forall (fun x : Int => 1 ≤ x) xs := by
    apply (Forall_Znth _ 0 xs).mpr
    intro i hi
    exact (PreH6 i ⟨hi.1, by omega⟩).1
  have hc := count_small_k xs k hp PreH1
  split_pure_spatial
  · cancel
  · dump_pre_spatial; exact hc.symm

end SimpleC.EE.LLM_bench.Algorithms.subarray_sum_less_than_k.subarray_sum_less_than_k_proof_manual
