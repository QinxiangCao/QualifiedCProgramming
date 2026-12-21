import SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.QCP_demos_LLM.generated.array_cases_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
open SimpleC.EE.QCP_demos_LLM.sll_lib

private noncomputable abbrev proofRules : AggregateRules :=
  { naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian }
private theorem array_context_eq : proofRules.IntArray = naive_C_Rules.IntArray := rfl
private theorem uint_context_eq : proofRules.UIntArray = naive_C_Rules.UIntArray := rfl
private noncomputable abbrev intArray := naive_C_Rules.IntArray
private noncomputable abbrev uintArray := naive_C_Rules.UIntArray

private theorem read_append_left (l r : List Int) (k : Int)
    (hk : 0 <= k ∧ k < Zlength l) : Znth k (l ++ r) 0 = Znth k l 0 := by
  change ListLib.Znth k (l ++ r) 0 = ListLib.Znth k l 0
  apply ListLib.app_Znth1
  change 0 <= k ∧ k < Zlength l
  exact hk

private theorem prefix_length (l : List Int) (i : Int)
    (hi : 0 <= i ∧ i <= Zlength l) : Zlength (sublist 0 i l) = i := by
  unfold Zlength
  rw [sublist_length 0 i l (by omega) (by omega)]
  simp only [Int.sub_zero]
  exact Int.toNat_of_nonneg hi.1

private theorem empty_slice (l : List Int) (i : Int) : sublist i i l = [] := by
  simp only [sublist, List.drop_take, Nat.sub_self, List.take_zero]

private theorem prefix_step (l : List Int) (i : Int)
    (hi : 0 <= i ∧ i < Zlength l) :
    sublist 0 i l ++ [Znth i l 0] = sublist 0 (i+1) l := by
  rw [sublist_split 0 (i+1) i l (by omega) (by omega), sublist_single 0 i l hi]

private theorem swap_step (l1 l2 : List Int) (n i : Int)
    (h1 : Zlength l1 = n) (h2 : Zlength l2 = n) (hi : 0 <= i ∧ i < n) :
    replace_Znth i (Znth i (sublist 0 i l2 ++ sublist i n l1) 0)
      (sublist 0 i l1 ++ sublist i n l2) = sublist 0 (i+1) l1 ++ sublist (i+1) n l2 := by
  have hp1 := prefix_length l1 i (by omega)
  have hp2 := prefix_length l2 i (by omega)
  rw [app_Znth2 0 (sublist 0 i l2) (sublist i n l1) i (by omega), hp2, Int.sub_self]
  rw [Znth_sublist 0 i 0 n l1 (by omega) (by omega), Int.zero_add]
  rw [sublist_split i n (i+1) l2 (by omega) (by omega), sublist_single 0 i l2 (by omega)]
  rw [replace_Znth_app_r i _ (sublist 0 i l1) _ (by omega),
      replace_Znth_nothing i (sublist 0 i l1) _ (by omega), hp1, Int.sub_self]
  change sublist 0 i l1 ++ Znth i l1 0 :: sublist (i+1) n l2 = _
  rw [← prefix_step l1 i (by omega), List.append_assoc]
  rfl

private theorem sum_step_eq (l : List Int) (n ret i : Int)
    (hi : i < n) (hi0 : 0 <= i) (hlen : Zlength l = n)
    (hret : ret = sum (sublist 0 i l)) :
    ret + Znth i l 0 = sum (sublist 0 (i + 1) l) := by
  rw [hret, sublist_split 0 (i + 1) i l (by omega)
    (by rw [hlen]; omega), sum_app]
  rw [sublist_single 0 i l (by rw [hlen]; omega)]
  simp [sum]

private theorem sum_at_end (l : List Int) (n ret i : Int)
    (hiLower : i >= n) (hiUpper : i <= n) (hlen : Zlength l = n)
    (hret : ret = sum (sublist 0 i l)) : ret = sum l := by
  have hi : i = n := by omega
  calc
    ret = sum (sublist 0 i l) := hret
    _ = sum l := congrArg sum (sublist_self l i (by omega))


theorem proof_of_arr_sum_entail_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.arr_sum_entail_wit_1 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.arr_sum_entail_wit_1
  try simp only [array_context_eq, uint_context_eq]
  left
  pre_process
  entailer!

theorem proof_of_arr_sum_entail_wit_2 : SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.arr_sum_entail_wit_2 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.arr_sum_entail_wit_2
  try simp only [array_context_eq, uint_context_eq]
  left
  pre_process
  prop_apply (uintArray.full_Zlength a n l)
  Intros_p hlen
  have heq := sum_step_eq l n ret i (by omega) (by omega) hlen (by assumption)
  have hp := prefix_length l (i+1) (by omega)
  have hne : sublist 0 (i+1) l ≠ [] := by
    intro h
    rw [h, Zlength_nil] at hp
    omega
  have hb := sum_bound_lt 100 (sublist 0 (i+1) l) hne (by
    intro k hk
    have hk' : k < i+1 := by change 0 <= k ∧ k < Zlength (sublist 0 (i+1) l) at hk; omega
    rw [Znth_sublist_lt 0 0 (i+1) l k (by omega) (by omega) (by omega)]
    simpa only [Int.zero_add] using PreH6 k (by omega))
  have hs : 0 <= ret + Znth i l 0 ∧ ret + Znth i l 0 < 2^32 := by
    change 0 <= sum (sublist 0 (i+1) l) ∧ sum (sublist 0 (i+1) l) < Zlength (sublist 0 (i+1) l) * 100 at hb
    rw [hp] at hb
    change 0 <= ret + Znth i l 0 ∧ ret + Znth i l 0 < 4294967296
    omega
  rw [unsigned_last_nbits_eq _ 32 hs]
  entailer!

theorem proof_of_arr_sum_return_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.arr_sum_return_wit_1 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.arr_sum_return_wit_1
  try simp only [array_context_eq, uint_context_eq]
  left
  pre_process
  prop_apply (uintArray.full_Zlength a n l)
  Intros_p hlen
  have heq := sum_at_end l n ret i (by omega) (by omega) hlen (by assumption)
  entailer!

theorem proof_of_array_copy1_entail_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.array_copy1_entail_wit_1 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.array_copy1_entail_wit_1
  try simp only [array_context_eq, uint_context_eq]
  left
  pre_process
  have hz : sublist 0 0 l = [] := rfl
  rw [hz]
  sep_apply (intArray.undef_full_to_undef_seg dest n)
  entailer!

theorem proof_of_array_copy1_entail_wit_2 : SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.array_copy1_entail_wit_2 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.array_copy1_entail_wit_2
  try simp only [array_context_eq, uint_context_eq]
  left
  pre_process
  prop_apply (intArray.full_Zlength src n l)
  Intros_p hlen
  rw [prefix_step l i (by omega)]
  entailer!

theorem proof_of_array_copy1_return_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.array_copy1_return_wit_1 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.array_copy1_return_wit_1
  try simp only [array_context_eq, uint_context_eq]
  left
  pre_process
  prop_apply (intArray.full_Zlength src n l)
  Intros_p hlen
  have hi : i = n := by omega
  subst i
  rw [sublist_self l n hlen.symm]
  rel_rw [intArray.undef_seg_empty]
  sep_apply (intArray.seg_to_full dest 0 n l)
  simp only [Int.zero_mul, Int.add_zero, Int.sub_zero]
  entailer!

theorem proof_of_array_concat_entail_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.array_concat_entail_wit_1 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.array_concat_entail_wit_1
  try simp only [array_context_eq, uint_context_eq]
  left
  pre_process
  have hz : sublist 0 0 l1 = [] := rfl
  rw [hz]
  sep_apply (intArray.undef_full_to_undef_seg ret (n+m))
  entailer!

theorem proof_of_array_concat_entail_wit_2 : SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.array_concat_entail_wit_2 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.array_concat_entail_wit_2
  try simp only [array_context_eq, uint_context_eq]
  left
  pre_process
  prop_apply (intArray.full_Zlength a n l1)
  Intros_p hlen
  rw [prefix_step l1 i (by omega)]
  entailer!

theorem proof_of_array_concat_entail_wit_3 : SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.array_concat_entail_wit_3 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.array_concat_entail_wit_3
  try simp only [array_context_eq, uint_context_eq]
  left
  pre_process
  prop_apply (intArray.full_Zlength a n l1)
  Intros_p hlen
  have hi : i = n := by omega
  subst i
  rw [sublist_self l1 n hlen.symm]
  have hz : sublist 0 0 l2 = [] := rfl
  rw [hz, List.append_nil]
  simp only [Int.add_zero]
  entailer!

theorem proof_of_array_concat_entail_wit_4 : SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.array_concat_entail_wit_4 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.array_concat_entail_wit_4
  try simp only [array_context_eq, uint_context_eq]
  left
  pre_process
  prop_apply (intArray.full_Zlength b m l2)
  Intros_p hlen
  rw [← prefix_step l2 i (by omega), ← List.append_assoc]
  have hi : n + (i+1) = n+i+1 := by omega
  rw [hi]
  entailer!

theorem proof_of_array_concat_return_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.array_concat_return_wit_1 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.array_concat_return_wit_1
  try simp only [array_context_eq, uint_context_eq]
  left
  pre_process
  prop_apply (intArray.full_Zlength b m l2)
  Intros_p hlen
  have hi : i = m := by omega
  subst i
  rw [sublist_self l2 m hlen.symm]
  rel_rw [intArray.undef_seg_empty]
  sep_apply (intArray.seg_to_full ret 0 (n+m) (l1 ++ l2))
  simp only [Int.zero_mul, Int.add_zero, Int.sub_zero]
  entailer!

theorem proof_of_array_swap_entail_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.array_swap_entail_wit_1 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.array_swap_entail_wit_1
  try simp only [array_context_eq, uint_context_eq]
  left
  pre_process
  have hz1 : sublist 0 0 l1 = [] := rfl
  have hz2 : sublist 0 0 l2 = [] := rfl
  rw [hz1, hz2, sublist_self l1 n (by omega), sublist_self l2 n (by omega)]
  entailer!

theorem proof_of_array_swap_entail_wit_2 : SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.array_swap_entail_wit_2 := by
  right
  intro l1 l2 n i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 state hs
  exact ⟨swap_step l1 l2 n i PreH6 PreH7 (by omega),
    swap_step l2 l1 n i PreH7 PreH6 (by omega), hs.2⟩

theorem proof_of_array_swap_return_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.array_swap_return_wit_1 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.array_swap_return_wit_1
  try simp only [array_context_eq, uint_context_eq]
  left
  pre_process
  have hi : i = n := by omega
  subst i
  rw [sublist_self l1 n (by omega), sublist_self l2 n (by omega), empty_slice, empty_slice]
  simp only [List.append_nil]
  entailer!

theorem proof_of_array_vector_sum_entail_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.array_vector_sum_entail_wit_1 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.array_vector_sum_entail_wit_1
  try simp only [array_context_eq, uint_context_eq]
  left
  pre_process
  sep_apply (uintArray.undef_full_to_undef_seg ret n)
  Exists ([] : List Int)
  entailer!
  all_goals first | rfl | (intro k hk; omega) | (rel_rw [uintArray.seg_empty]; entailer!)

theorem proof_of_array_vector_sum_entail_wit_2 : SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.array_vector_sum_entail_wit_2 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.array_vector_sum_entail_wit_2
  try simp only [array_context_eq, uint_context_eq]
  left
  pre_process
  have hlen : Zlength (l3 ++ [Znth i l1 0 + Znth i l2 0]) = i+1 := by
    simp only [Zlength_app, Zlength_cons, Zlength_nil, PreH6]; omega
  have hread : ∀ k, 0 <= k ∧ k < i+1 → Znth k (l3 ++ [Znth i l1 0 + Znth i l2 0]) 0 = Znth k l1 0 + Znth k l2 0 := by
    intro k hk
    by_cases hki : k < i
    · rw [read_append_left l3 _ k (by omega)]
      exact PreH9 k (by omega)
    · have hki : k = i := by omega
      subst k
      rw [app_Znth2 0 l3 _ i (by omega), PreH6, Int.sub_self]
      rfl
  Exists (l3 ++ [Znth i l1 0 + Znth i l2 0])
  entailer!

theorem proof_of_array_vector_sum_return_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.array_vector_sum_return_wit_1 := by
  right
  pre_process

theorem proof_of_pointwise_mul_entail_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.pointwise_mul_entail_wit_1 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.pointwise_mul_entail_wit_1
  try simp only [array_context_eq, uint_context_eq]
  left
  pre_process
  sep_apply (uintArray.undef_full_to_undef_seg c n)
  Exists ([] : List Int)
  entailer!
  all_goals first | rfl | (intro k hk; omega) | (rel_rw [uintArray.seg_empty]; entailer!)

theorem proof_of_pointwise_mul_entail_wit_2 : SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.pointwise_mul_entail_wit_2 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.pointwise_mul_entail_wit_2
  try simp only [array_context_eq, uint_context_eq]
  left
  pre_process
  have hlen : Zlength (l3 ++ [Znth i l1 0 * Znth i l2 0]) = i+1 := by
    simp only [Zlength_app, Zlength_cons, Zlength_nil, PreH6]; omega
  have hread : ∀ k, 0 <= k ∧ k < i+1 → Znth k (l3 ++ [Znth i l1 0 * Znth i l2 0]) 0 = Znth k l1 0 * Znth k l2 0 := by
    intro k hk
    by_cases hki : k < i
    · rw [read_append_left l3 _ k (by omega)]
      exact PreH9 k (by omega)
    · have hki : k = i := by omega
      subst k
      rw [app_Znth2 0 l3 _ i (by omega), PreH6, Int.sub_self]
      rfl
  Exists (l3 ++ [Znth i l1 0 * Znth i l2 0])
  entailer!

theorem proof_of_pointwise_mul_return_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.pointwise_mul_return_wit_1 := by
  right
  pre_process

theorem manual_array_max_entail_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.array_max_entail_wit_1 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.array_max_entail_wit_1
  try simp only [array_context_eq, uint_context_eq]
  pre_process
  entailer!
  all_goals first | rfl | (intros; omega)

theorem proof_of_array_max_entail_wit_2_1 : SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.array_max_entail_wit_2_1 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.array_max_entail_wit_2_1
  try simp only [array_context_eq, uint_context_eq]
  left
  pre_process
  have hm : ∃ k, ((0 <= k ∧ k < i+1) ∧ Znth i l 0 = Znth k l 0) ∧
      ∀ k, 0 <= k ∧ k < i+1 → Znth k l 0 <= Znth i l 0 := by
    refine ⟨i, ⟨by omega, rfl⟩, ?_⟩
    intro k hk
    by_cases hki : k = i
    · subst k; omega
    · rcases PreH9 (by omega) with ⟨_, _, hm⟩
      have hb := hm k (by omega)
      omega
  entailer!

theorem proof_of_array_max_entail_wit_2_2 : SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.array_max_entail_wit_2_2 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.array_max_entail_wit_2_2
  try simp only [array_context_eq, uint_context_eq]
  left
  pre_process
  have hi : 0 < i := by
    by_contra hh
    have hz : i = 0 := by omega
    have hv := PreH8 hz
    have hb := PreH7 i (by omega)
    omega
  rcases PreH9 hi with ⟨k0, ⟨hk0, hv⟩, hm⟩
  have hm' : ∃ k, ((0 <= k ∧ k < i+1) ∧ v = Znth k l 0) ∧
      ∀ k, 0 <= k ∧ k < i+1 → Znth k l 0 <= v := by
    refine ⟨k0, ⟨by omega, hv⟩, ?_⟩
    intro k hk
    by_cases hki : k = i
    · subst k; exact PreH1
    · exact hm k (by omega)
  entailer!

theorem proof_of_array_max_return_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.array_max_return_wit_1 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.array_max_return_wit_1
  try simp only [array_context_eq, uint_context_eq]
  left
  pre_process
  have hi : i = n := by omega
  subst i
  entailer!

theorem proof_of_memset_entail_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.memset_entail_wit_1 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.memset_entail_wit_1
  try simp only [array_context_eq, uint_context_eq]
  left
  pre_process
  sep_apply (intArray.undef_full_to_undef_seg a n)
  Exists ([] : List Int)
  entailer!
  all_goals first | rfl | (intro k hk; omega) | (rel_rw [intArray.seg_empty]; entailer!)

theorem proof_of_memset_entail_wit_2 : SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.memset_entail_wit_2 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.memset_entail_wit_2
  try simp only [array_context_eq, uint_context_eq]
  left
  pre_process
  have hlen : Zlength (l ++ [value]) = i+1 := by
    simp only [Zlength_app, Zlength_cons, Zlength_nil, PreH6]; omega
  have hread : ∀ k, 0 <= k ∧ k < i+1 → Znth k (l ++ [value]) 0 = value := by
    intro k hk
    by_cases hki : k < i
    · rw [read_append_left l _ k (by omega)]
      exact PreH7 k (by omega)
    · have hki : k = i := by omega
      subst k
      rw [app_Znth2 0 l _ i (by omega), PreH6, Int.sub_self]
      rfl
  Exists (l ++ [value])
  entailer!

theorem proof_of_memset_return_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.memset_return_wit_1 := by
  right
  pre_process

theorem proof_of_array_to_list_entail_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.array_to_list_entail_wit_1 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.array_to_list_entail_wit_1
  try simp only [array_context_eq, uint_context_eq]
  left
  pre_process
  subst retval_next
  Exists (Znth 0 l 0)
  simp only [Int.sub_self, sublist, Int.toNat_zero, List.take_zero, List.drop_zero, sllseg]
  entailer!

theorem proof_of_array_to_list_entail_wit_2 : SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.array_to_list_entail_wit_2 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.array_to_list_entail_wit_2
  try simp only [array_context_eq, uint_context_eq]
  left
  pre_process
  prop_apply (intArray.full_Zlength a n l)
  Intros_p hlen
  subst retval_next
  letI : CEnv := array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sllseg_len1 tail v retval (by simpa only [NULL] using PreH7))
  sep_apply (sllseg_sllseg head tail retval (sublist 0 (i-1) l) [v])
  rw [PreH10, prefix_step l (i-1) (by omega)]
  have hidx : i-1+1 = i+1-1 := by omega
  rw [hidx]
  have hidx' : i+1-1 = i := by omega
  rw [hidx']
  Exists (Znth i l 0)
  entailer!

theorem proof_of_array_to_list_return_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.array_to_list_return_wit_1 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.array_to_list_return_wit_1
  try simp only [array_context_eq, uint_context_eq]
  left
  pre_process
  prop_apply (intArray.full_Zlength a n l)
  Intros_p hlen
  have hi : i = n := by omega
  subst i
  letI : CEnv := array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sllseg_len1 tail v 0 (by simpa only [NULL] using PreH5))
  sep_apply (sllseg_0_sll tail [v])
  sep_apply (sllseg_sll head tail (sublist 0 (n-1) l) [v])
  rw [PreH8, prefix_step l (n-1) (by omega)]
  have hidx : n-1+1 = n := by omega
  rw [hidx, sublist_self l n hlen.symm]
  entailer!

theorem proof_of_array_to_list_return_wit_2 : SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.array_to_list_return_wit_2 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal.array_to_list_return_wit_2
  try simp only [array_context_eq, uint_context_eq]
  left
  pre_process
  subst n
  prop_apply (intArray.full_Zlength a 0 l)
  Intros_p hlen
  have hz : l = [] := by
    apply List.eq_nil_of_length_eq_zero
    change (l.length : Int) = 0 at hlen
    omega
  subst l
  simp only [sll]
  entailer!

end SimpleC.EE.QCP_demos_LLM.generated.array_cases_proof_manual
