import SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_goal

set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]

section
open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion
local instance : SacContext := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_goal.quicksort_goalSacContext
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

theorem proof_of_partition_safety_wit_12 : SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_goal.partition_safety_wit_12 := by
  LLM_pre_process (first | omega | decide)
  intro state hh
  have hn : n < 2147483648 := hh.1.2.2.1.2.2
  change i + 1 ≤ 2147483647 ∧ -2147483648 ≤ i + 1
  omega
end

theorem proof_of_compare_int_return_wit_1_split_goal_1 : SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_goal.compare_int_return_wit_1_split_goal_1 := by
  intro x y hxy hyx
  change (x < y ∧ (0 : Int) < 0) ∨ (x = y ∧ (0 : Int) = 0) ∨ (x > y ∧ (0 : Int) > 0)
  exact Or.inr (Or.inl ⟨by omega, rfl⟩)

theorem proof_of_compare_int_return_wit_2_split_goal_1 : SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_goal.compare_int_return_wit_2_split_goal_1 := by
  intro x y hxy hyx
  change (x < y ∧ (1 : Int) < 0) ∨ (x = y ∧ (1 : Int) = 0) ∨ (x > y ∧ (1 : Int) > 0)
  exact Or.inr (Or.inr ⟨hxy, by omega⟩)

theorem proof_of_compare_int_return_wit_3_split_goal_1 : SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_goal.compare_int_return_wit_3_split_goal_1 := by
  intro x y hxy
  change (x < y ∧ (-1 : Int) < 0) ∨ (x = y ∧ (-1 : Int) = 0) ∨ (x > y ∧ (-1 : Int) > 0)
  exact Or.inl ⟨hxy, by omega⟩

theorem proof_of_partition_entail_wit_1_split_goal_1 : SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_goal.partition_entail_wit_1_split_goal_1 := by
  intro l cmp0 n low high cmp he h0 hl hh
  rw [AUXLib.Zsublist_nil l _ _ (by omega)]
  exact AUXLib.Forall.nil

theorem proof_of_partition_entail_wit_1_split_goal_2 : SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_goal.partition_entail_wit_1_split_goal_2 := by
  intro l cmp0 n low high cmp he h0 hl hh
  rw [AUXLib.Zsublist_nil l _ _ (by omega)]
  exact AUXLib.Forall.nil

theorem proof_of_partition_entail_wit_1_split_goal_3 : SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_goal.partition_entail_wit_1_split_goal_3 := by
  intro l cmp0 n low high cmp he h0 hl hh
  exact quicksort_hoare_swap_index.quicksort_lib.same_outside_range_refl l low high

theorem proof_of_partition_entail_wit_1_split_goal_4 : SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_goal.partition_entail_wit_1_split_goal_4 := by
  intro l cmp0 n low high cmp he h0 hl hh
  exact List.Perm.refl l

theorem proof_of_partition_entail_wit_2_2_split_goal_1 : SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_goal.partition_entail_wit_2_2_split_goal_1 := by
  intro l cmp0 n low high cmp l1 pivot i j retval hres hcomp hj hp hlow hhigh hn hi hij hjh hperm hout hpx hleft hright
  have hv : pivot < AUXLib.Znth j l1 0 := by
    rcases hcomp with h | h | h <;> omega
  exact extend_sublist__partition_transition _ l1 (i + 1) j (by omega) (by omega) hright hv

theorem proof_of_quicksort_range_return_wit_3_split_goal_1 : SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_goal.quicksort_range_return_wit_3_split_goal_1 := by
  intro l n left right cmp retval old newer h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  have he : retval = right := by omega
  subst retval
  exact left_endpoint_combine__recursive_combine old newer left right h13 h11 h2 h3 h10 h4

theorem proof_of_quicksort_range_return_wit_3_split_goal_2 : SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_goal.quicksort_range_return_wit_3_split_goal_2 := by
  intro l n left right cmp retval old newer h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  exact SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_swap_index.quicksort_lib.same_outside_range_trans l old newer left right h9
    (SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_swap_index.quicksort_lib.same_outside_range_weaken old newer left (retval-1) left right (by omega) (by omega) h3)

theorem proof_of_quicksort_range_return_wit_3_split_goal_3 : SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_goal.quicksort_range_return_wit_3_split_goal_3 := by
  intro l n left right cmp retval old newer h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  exact h8.trans h2

theorem proof_of_quicksort_range_return_wit_4_split_goal_1 : SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_goal.quicksort_range_return_wit_4_split_goal_1 := by
  intro l n left right cmp hle hn hl hr hrn
  intro i j hi hij hj
  have he : i = j := by omega
  rw [he]

theorem proof_of_quicksort_range_return_wit_4_split_goal_2 : SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_goal.quicksort_range_return_wit_4_split_goal_2 := by
  intro l n left right cmp hle hn hl hr hrn
  exact ⟨rfl, fun _ _ _ => rfl⟩

theorem proof_of_quicksort_range_return_wit_4_split_goal_3 : SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_goal.quicksort_range_return_wit_4_split_goal_3 := by
  intro l n left right cmp hle hn hl hr hrn
  exact List.Perm.refl l

theorem proof_of_compare_int_return_wit_1 : SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_goal.compare_int_return_wit_1 := by
  apply Or.inr
  intro x y hxy hyx st h
  exact ⟨proof_of_compare_int_return_wit_1_split_goal_1 x y hxy hyx, h.2⟩

theorem proof_of_compare_int_return_wit_2 : SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_goal.compare_int_return_wit_2 := by
  apply Or.inr
  intro x y hxy hyx st h
  exact ⟨proof_of_compare_int_return_wit_2_split_goal_1 x y hxy hyx, h.2⟩

theorem proof_of_compare_int_return_wit_3 : SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_goal.compare_int_return_wit_3 := by
  apply Or.inr
  intro x y hxy st h
  exact ⟨proof_of_compare_int_return_wit_3_split_goal_1 x y hxy, h.2⟩

theorem proof_of_partition_entail_wit_1 : SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_goal.partition_entail_wit_1 := by
  apply Or.inr
  intro l cmp0 n low high cmp he h0 hl hh st hs
  have h1 := proof_of_partition_entail_wit_1_split_goal_1 l cmp0 n low high cmp he h0 hl hh
  have h2 := proof_of_partition_entail_wit_1_split_goal_2 l cmp0 n low high cmp he h0 hl hh
  have h3 := proof_of_partition_entail_wit_1_split_goal_3 l cmp0 n low high cmp he h0 hl hh
  have h4 := proof_of_partition_entail_wit_1_split_goal_4 l cmp0 n low high cmp he h0 hl hh
  subst cmp
  exact ⟨h1, h2, h3, h4, hs.2.1, hs.2.2, hs.2.2⟩

theorem proof_of_partition_entail_wit_2_1 : SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_goal.partition_entail_wit_2_1 := by
  apply Or.inl
  intro l cmp0 arr n low high cmp xs pivot i j retval hres hcomp hj hp hlow hhigh hn hi hij hjh hperm hout hpx hleft hright st hs
  have hlen := SimpleC.SL.SeparationLogic.naive_C_Rules.IntArray.full_Zlength arr n
    (AUXLib.replace_Znth j (AUXLib.Znth (i + 1) xs 0)
      (AUXLib.replace_Znth (i + 1) (AUXLib.Znth j xs 0) xs)) st hs.1
  change AUXLib.Zlength (AUXLib.replace_Znth j (AUXLib.Znth (i + 1) xs 0)
    (AUXLib.replace_Znth (i + 1) (AUXLib.Znth j xs 0) xs)) = n at hlen
  simp only [AUXLib.Zlength_replace_Znth] at hlen
  have hv : AUXLib.Znth j xs 0 ≤ pivot := by
    rcases hcomp with h | h | h <;> omega
  have hnew := loop_swap_preserves__partition_transition xs low (i + 1) j high pivot
    hlow (by omega) (by omega) hj (by omega) hpx hleft hright hv
  have hswap := quicksort_hoare_swap_index.quicksort_lib.lomuto_permutation_swap_Znth
    xs (i + 1) j 0 (by omega) (by omega)
  have hsame := quicksort_hoare_swap_index.quicksort_lib.same_outside_range_swap_inside
    xs low high (i + 1) j hlow (by omega) (by omega) (by omega)
  exact ⟨_, hp, hlow, hhigh, hn, (show low - 1 ≤ i + 1 by omega),
    (show i + 1 < j + 1 by omega), (show j + 1 ≤ high by omega), hperm.trans hswap,
    quicksort_hoare_swap_index.quicksort_lib.same_outside_range_trans l xs _ low high hout hsame,
    hnew.2.2, hnew.1, hnew.2.1, hs.1, hs.2.2.1, hs.2.2.2.2⟩

theorem proof_of_partition_entail_wit_2_2 : SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_goal.partition_entail_wit_2_2 := by
  apply Or.inr
  intro l cmp0 n low high cmp l1 pivot i j retval hres hcomp hj hp hlow hhigh hn hi hij hjh hperm hout hpx hleft hright st hs
  have hv := proof_of_partition_entail_wit_2_2_split_goal_1 l cmp0 n low high cmp l1 pivot i j retval hres hcomp hj hp hlow hhigh hn hi hij hjh hperm hout hpx hleft hright
  exact ⟨hv, hs.2.1, hs.2.2.2.1, hs.2.2.2.2.2⟩

theorem proof_of_partition_return_wit_1 : SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_goal.partition_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_goal.partition_return_wit_1
  left
  intro l cmp0 arr n low high cmp current pivot i j hj hp hlo hlh hhn hli hij hjh hperm hout hpivot hleft hright
  intro st hs
  have hlen := (SimpleC.SL.SeparationLogic.naive_C_Rules).IntArray.full_Zlength arr n _ st hs.1
  simp only [AUXLib.Zlength_replace_Znth] at hlen
  change AUXLib.Zlength current = n at hlen
  have hpoint (P : Int → Prop) (lo hi : Int)
      (hlo' : 0 ≤ lo) (hord : lo ≤ hi) (hhi : hi ≤ AUXLib.Zlength current)
      (h : AUXLib.Forall P (AUXLib.sublist lo hi current)) :
      ∀ k, (lo ≤ k ∧ k < hi) → P (AUXLib.Znth k current 0) := by
    intro k hk
    have hr : 0 ≤ k-lo ∧ k-lo < AUXLib.Zlength (AUXLib.sublist lo hi current) := by
      have hsublen : AUXLib.Zlength (AUXLib.sublist lo hi current) = hi-lo :=
        ListLib.Zlength_sublist lo hi current ⟨hlo', hord⟩ hhi
      rw [hsublen]
      omega
    have hv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_swap_index.quicksort_lib.lomuto_Forall_Znth P (AUXLib.sublist lo hi current) (k-lo) 0 h hr
    rw [AUXLib.Znth_sublist 0 lo (k-lo) hi current hlo' (by omega)] at hv
    simpa only [Int.sub_add_cancel] using hv
  have hpart := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_swap_index.quicksort_lib.partitioned_at_after_lomuto_final_swap current low high pivot i hlo (by omega) hli (by omega) hpivot
    (fun k hk => hpoint (fun x => x ≤ pivot) low (i+1) hlo (by omega) (by omega) hleft k (by omega))
    (fun k hk => hpoint (fun x => pivot < x) (i+1) j (by omega) (by omega) (by omega) hright k (by omega))
  have hperm' := hperm.trans (SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_swap_index.quicksort_lib.lomuto_permutation_swap_Znth current (i+1) high 0 (by omega) (by omega))
  have hout' := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_swap_index.quicksort_lib.same_outside_range_trans l current _ low high hout
    (SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_swap_index.quicksort_lib.same_outside_range_swap_inside current low high (i+1) high hlo (by omega) (by omega) (by omega))
  refine ⟨_, ?_, ?_, hperm', hout', hpart, hs.1, hs.2.2⟩
  · change low ≤ i+1
    omega
  · change i+1 ≤ high
    omega

theorem proof_of_partition_which_implies_wit_1 : SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_goal.partition_which_implies_wit_1 := by
  apply Or.inl
  intro cmp st h
  refine ⟨h.1, h.2.1, ?_, h.2.2⟩
  rcases h.2.2 with ⟨hn, F, hF, hSpec⟩
  refine ⟨hn, F, hF, ?_⟩
  apply SimpleC.SL.FunAssertion.HoareFun_conseq _ _ _ _ ?_ ?_ F st hSpec
  · intro args state hpre
    exact hpre.2
  · intro args result state hpost
    exact hpost

theorem proof_of_quicksort_range_return_wit_1 : SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_goal.quicksort_range_return_wit_1 := by
  apply Or.inl
  intro l arr n left right cmp retval old mid newer h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
  intro st h
  have hlen := (SimpleC.SL.SeparationLogic.naive_C_Rules.IntArray.full_Zlength arr n newer) st h.1
  change AUXLib.Zlength newer = n at hlen
  have sorted := combine_both__recursive_combine old mid newer left right retval h16 (by omega) h5 h1 h6 h2 h13 h7 h3
  have outside := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_swap_index.quicksort_lib.same_outside_range_trans l old newer left right h12
    (SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_swap_index.quicksort_lib.same_outside_range_trans old mid newer left right
      (SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_swap_index.quicksort_lib.same_outside_range_weaken old mid left (retval-1) left right (by omega) (by omega) h6)
      (SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_swap_index.quicksort_lib.same_outside_range_weaken mid newer (retval+1) right left right (by omega) (by omega) h2))
  exact ⟨newer, (h11.trans h5).trans h1, outside, sorted, h.1, h.2.1⟩

theorem proof_of_quicksort_range_return_wit_2 : SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_goal.quicksort_range_return_wit_2 := by
  apply Or.inl
  intro l arr n left right cmp retval old newer h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  intro st h
  have hlen := (SimpleC.SL.SeparationLogic.naive_C_Rules.IntArray.full_Zlength arr n newer) st h.1
  change AUXLib.Zlength newer = n at hlen
  have sorted := combine_right__recursive_combine old newer left right retval h13 (by omega) (by omega) h1 h2 h10 h3
  have outside := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_swap_index.quicksort_lib.same_outside_range_trans l old newer left right h9
    (SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_swap_index.quicksort_lib.same_outside_range_weaken old newer (retval+1) right left right (by omega) (by omega) h2)
  exact ⟨newer, h8.trans h1, outside, sorted, h.1, h.2.1⟩

theorem proof_of_quicksort_range_return_wit_3 : SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_goal.quicksort_range_return_wit_3 := by
  apply Or.inr
  intro l n left right cmp retval old newer h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  have sorted := proof_of_quicksort_range_return_wit_3_split_goal_1 l n left right cmp retval old newer h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  have outside := proof_of_quicksort_range_return_wit_3_split_goal_2 l n left right cmp retval old newer h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  have perm := proof_of_quicksort_range_return_wit_3_split_goal_3 l n left right cmp retval old newer h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  intro st h
  exact ⟨sorted, outside, perm, h.2.1, h.2.2.1⟩

theorem proof_of_quicksort_range_return_wit_4 : SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_goal.quicksort_range_return_wit_4 := by
  apply Or.inr
  intro l n left right cmp hle hn hl hr hrn m hm
  exact ⟨proof_of_quicksort_range_return_wit_4_split_goal_1 l n left right cmp hle hn hl hr hrn,
    proof_of_quicksort_range_return_wit_4_split_goal_2 l n left right cmp hle hn hl hr hrn,
    proof_of_quicksort_range_return_wit_4_split_goal_3 l n left right cmp hle hn hl hr hrn,
    hm.2.1, hm.2.2⟩




theorem proof_of_quicksort_return_wit_1 : SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_goal.quicksort_return_wit_1 := by
  apply Or.inl
  intro l arr n cmp l1 hperm hout hsorted hn hn0 hnmax m hm
  have hlen := ({ SimpleC.SL.SeparationLogic.naive_C_Rules with
    Arch := SimpleC.SL.CArch.Arch32, Endian := SimpleC.SL.CArch.BigEndian } :
    SimpleC.SL.SeparationLogic.AggregateRules).IntArray.full_Zlength arr n l1 m hm.1
  change AUXLib.Zlength l1 = n at hlen
  have hinc := full_range_increasing__public_result l1 (by simpa only [hlen] using hsorted)
  exact ⟨l1, hperm, hinc, hm.1, hm.2.1⟩

theorem proof_of_quicksort_return_wit_2 : SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_goal.quicksort_return_wit_2 := by
  apply Or.inl
  intro l arr n cmp hn hn0 hnmax m hm
  have hlen := ({ SimpleC.SL.SeparationLogic.naive_C_Rules with
    Arch := SimpleC.SL.CArch.Arch32, Endian := SimpleC.SL.CArch.BigEndian } :
    SimpleC.SL.SeparationLogic.AggregateRules).IntArray.full_Zlength arr n l m hm.1
  change AUXLib.Zlength l = n at hlen
  have hinc := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_swap_index.quicksort_lib.increasing_length_le_1 l (by omega)
  exact ⟨l, List.Perm.refl l, hinc, hm.1, hm.2⟩


end SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_proof_manual
