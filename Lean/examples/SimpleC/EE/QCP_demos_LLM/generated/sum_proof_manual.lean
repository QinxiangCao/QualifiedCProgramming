import SimpleC.EE.QCP_demos_LLM.generated.sum_goal
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.QCP_demos_LLM.generated.sum_proof_manual
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩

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

private theorem sum_add_safe_nonzero (l : List Int) (n ret i : Int)
    (hi : i < n) (hi0 : 0 <= i) (hn : n < 100) (hiz : i ≠ 0)
    (hlen : Zlength l = n)
    (hret : ret = sum (sublist 0 i l))
    (hbound : forall j : Int, 0 <= j ∧ j < n ->
      0 <= Znth j l 0 ∧ Znth j l 0 < 100) :
    ret + Znth i l 0 <= INT_MAX ∧ INT_MIN <= ret + Znth i l 0 := by
  have hitem := hbound i ⟨hi0, hi⟩
  have hsubLen : i = Int.ofNat (sublist 0 i l).length := by
    rw [sublist_length 0 i l (by omega) (by rw [hlen]; omega)]
    simpa only [Int.sub_zero] using (Int.toNat_of_nonneg hi0).symm
  have hnonempty : sublist 0 i l ≠ [] := by
    intro hempty
    have hz : Int.ofNat (sublist 0 i l).length = 0 := by simp [hempty]
    omega
  have hsum := sum_bound_lt 100 (sublist 0 i l) hnonempty (by
    intro j hj
    rw [Znth_sublist_lt 0 0 i l j (by omega)
      (by rw [hlen]; omega) (by omega)]
    simpa using hbound j (by omega))
  have hretBounds : 0 <= ret ∧ ret < i * 100 := by
    constructor
    · rw [hret]
      exact hsum.1
    · calc
        ret = sum (sublist 0 i l) := hret
        _ < Int.ofNat (sublist 0 i l).length * 100 := hsum.2
        _ = i * 100 := by rw [← hsubLen]
  have hmin : INT_MIN <= 0 := by decide
  have hmax : (10000 : Int) <= INT_MAX := by decide
  omega

private theorem initial_sum (l : List Int) : (0 : Int) = sum (sublist 0 0 l) := by
  simp [sublist, sum]


private noncomputable abbrev proofRules : AggregateRules :=
  { naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian }
private theorem array_context_eq : proofRules.IntArray = naive_C_Rules.IntArray := rfl

private theorem sum_add_safe (l : List Int) (n ret i : Int)
    (hi : i < n) (hi0 : 0 <= i) (hn : n < 100) (hlen : Zlength l = n)
    (hret : ret = sum (sublist 0 i l))
    (hbound : forall j : Int, 0 <= j ∧ j < n -> 0 <= Znth j l 0 ∧ Znth j l 0 < 100) :
    ret + Znth i l 0 <= INT_MAX ∧ INT_MIN <= ret + Znth i l 0 := by
  by_cases hz : i = 0
  · subst i
    have hr : ret = 0 := by simpa only [sublist, sum, Int.toNat_zero, List.take_zero, List.drop_zero] using hret
    have hb := hbound 0 ⟨by omega, by omega⟩
    simp only [INT_MIN, INT_MAX]
    omega
  · exact sum_add_safe_nonzero l n ret i hi hi0 hn hz hlen hret hbound

theorem proof_of_arr_sum_safety_wit_3 : SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_safety_wit_3 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_safety_wit_3
  simp only [array_context_eq]
  left
  pre_process
  prop_apply (naive_C_Rules.IntArray.full_Zlength a n l)
  Intros
  have hsafe := sum_add_safe l n ret i (by omega) (by omega) (by omega) (by assumption) (by assumption) (by assumption)
  entailer!

theorem proof_of_arr_sum_entail_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_entail_wit_1 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_entail_wit_1
  simp only [array_context_eq]
  left
  pre_process
  entailer!

theorem proof_of_arr_sum_entail_wit_2 : SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_entail_wit_2 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_entail_wit_2
  simp only [array_context_eq]
  left
  pre_process
  prop_apply (naive_C_Rules.IntArray.full_Zlength a n l)
  Intros
  have heq := sum_step_eq l n ret i (by omega) (by omega) (by assumption) (by assumption)
  entailer!

theorem proof_of_arr_sum_return_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_return_wit_1 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_return_wit_1
  simp only [array_context_eq]
  left
  pre_process
  prop_apply (naive_C_Rules.IntArray.full_Zlength a n l)
  Intros
  have heq := sum_at_end l n ret i (by omega) (by omega) (by assumption) (by assumption)
  entailer!

theorem proof_of_arr_sum_do_while_safety_wit_6 : SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_do_while_safety_wit_6 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_do_while_safety_wit_6
  simp only [array_context_eq]
  left
  pre_process
  prop_apply (naive_C_Rules.IntArray.full_Zlength a n l)
  Intros
  have hsafe := sum_add_safe l n ret i (by omega) (by omega) (by omega) (by assumption) (by assumption) (by assumption)
  entailer!

theorem proof_of_arr_sum_do_while_entail_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_do_while_entail_wit_1 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_do_while_entail_wit_1
  simp only [array_context_eq]
  left
  pre_process
  prop_apply (naive_C_Rules.IntArray.full_Zlength a n l)
  Intros
  have heq := sum_step_eq l n ret i (by omega) (by omega) (by assumption) (by assumption)
  entailer!

theorem proof_of_arr_sum_do_while_entail_wit_2 : SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_do_while_entail_wit_2 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_do_while_entail_wit_2
  simp only [array_context_eq]
  left
  pre_process
  prop_apply (naive_C_Rules.IntArray.full_Zlength a n l)
  Intros
  have heq := sum_step_eq l n 0 0 (by omega) (by omega) (by assumption) (initial_sum l)
  entailer!

theorem proof_of_arr_sum_do_while_return_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_do_while_return_wit_1 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_do_while_return_wit_1
  simp only [array_context_eq]
  left
  pre_process
  prop_apply (naive_C_Rules.IntArray.full_Zlength a n l)
  Intros
  have heq := sum_at_end l n ret i (by omega) (by omega) (by assumption) (by assumption)
  entailer!

theorem proof_of_arr_sum_for_safety_wit_3 : SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_for_safety_wit_3 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_for_safety_wit_3
  simp only [array_context_eq]
  left
  pre_process
  prop_apply (naive_C_Rules.IntArray.full_Zlength a n l)
  Intros
  have hsafe := sum_add_safe l n ret i (by omega) (by omega) (by omega) (by assumption) (by assumption) (by assumption)
  entailer!

theorem proof_of_arr_sum_for_entail_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_for_entail_wit_1 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_for_entail_wit_1
  simp only [array_context_eq]
  left
  pre_process
  entailer!

theorem proof_of_arr_sum_for_entail_wit_2 : SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_for_entail_wit_2 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_for_entail_wit_2
  simp only [array_context_eq]
  left
  pre_process
  prop_apply (naive_C_Rules.IntArray.full_Zlength a n l)
  Intros
  have heq := sum_step_eq l n ret i (by omega) (by omega) (by assumption) (by assumption)
  entailer!

theorem proof_of_arr_sum_for_return_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_for_return_wit_1 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_for_return_wit_1
  simp only [array_context_eq]
  left
  pre_process
  prop_apply (naive_C_Rules.IntArray.full_Zlength a n l)
  Intros
  have heq := sum_at_end l n ret i (by omega) (by omega) (by assumption) (by assumption)
  entailer!

theorem proof_of_arr_sum_which_implies_safety_wit_3 : SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_which_implies_safety_wit_3 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_which_implies_safety_wit_3
  simp only [array_context_eq]
  left
  pre_process
  prop_apply (naive_C_Rules.IntArray.full_Zlength a n l)
  Intros
  have hsafe := sum_add_safe l n ret i (by omega) (by omega) (by omega) (by assumption) (by assumption) (by assumption)
  entailer!

theorem proof_of_arr_sum_which_implies_entail_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_which_implies_entail_wit_1 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_which_implies_entail_wit_1
  simp only [array_context_eq]
  left
  pre_process
  entailer!

theorem proof_of_arr_sum_which_implies_entail_wit_2 : SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_which_implies_entail_wit_2 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_which_implies_entail_wit_2
  simp only [array_context_eq]
  left
  pre_process
  prop_apply (naive_C_Rules.IntArray.full_Zlength a n l)
  Intros
  have heq := sum_step_eq l n ret i (by omega) (by omega) (by assumption) (by assumption)
  entailer!

theorem proof_of_arr_sum_which_implies_return_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_which_implies_return_wit_1 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_which_implies_return_wit_1
  simp only [array_context_eq]
  left
  pre_process
  prop_apply (naive_C_Rules.IntArray.full_Zlength a n l)
  Intros
  have heq := sum_at_end l n ret i (by omega) (by omega) (by assumption) (by assumption)
  entailer!

theorem proof_of_arr_sum_update_safety_wit_3 : SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_update_safety_wit_3 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_update_safety_wit_3
  simp only [array_context_eq]
  left
  pre_process
  have hread : Znth i l1 0 = Znth i l 0 := PreH10 i (by omega)
  rw [hread]
  have hsafe := sum_add_safe l n ret i (by omega) (by omega) (by omega) (by omega) (by assumption) (by assumption)
  entailer!

theorem proof_of_arr_sum_update_entail_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_update_entail_wit_1 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_update_entail_wit_1
  simp only [array_context_eq]
  left
  pre_process
  prop_apply (naive_C_Rules.IntArray.full_Zlength a n l)
  Exists l
  entailer_with (omega)

theorem proof_of_arr_sum_update_entail_wit_2 : SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_update_entail_wit_2 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_update_entail_wit_2
  simp only [array_context_eq]
  left
  pre_process
  have heq := sum_step_eq l n ret i (by omega) (by omega) PreH6.symm PreH11
  rw [← PreH10 i (by omega)] at heq
  Exists (replace_Znth i 0 l1)
  have hlen : n = Zlength (replace_Znth i 0 l1) := by simpa only [Zlength_replace_Znth] using PreH7
  have hz : ∀ k, 0 <= k ∧ k < i+1 → Znth k (replace_Znth i 0 l1) 0 = 0 := by
    intro k hk
    by_cases hki : k = i
    · subst k
      exact Znth_replace_Znth_Same 0 l1 i 0 (by omega)
    · rw [Znth_replace_Znth_Diff 0 l1 i k 0 (by omega) (by omega) (by omega)]
      exact PreH9 k (by omega)
  have hrest : ∀ k, i+1 <= k ∧ k < n → Znth k (replace_Znth i 0 l1) 0 = Znth k l 0 := by
    intro k hk
    rw [Znth_replace_Znth_Diff 0 l1 i k 0 (by omega) (by omega) (by omega)]
    exact PreH10 k (by omega)
  entailer!

theorem proof_of_arr_sum_update_return_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_update_return_wit_1 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_update_return_wit_1
  simp only [array_context_eq]
  left
  pre_process
  have heq := sum_at_end l n ret i (by omega) (by omega) PreH6.symm PreH11
  Exists l1
  entailer!

theorem proof_of_arr_sum_pointer_safety_wit_4 : SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_pointer_safety_wit_4 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_pointer_safety_wit_4
  simp only [array_context_eq]
  left
  pre_process
  prop_apply (naive_C_Rules.IntArray.full_Zlength a n l)
  Intros
  have hsafe := sum_add_safe l n ret i (by omega) (by omega) (by omega) (by assumption) (by assumption) (by assumption)
  entailer!

theorem proof_of_arr_sum_pointer_entail_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_pointer_entail_wit_1 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_pointer_entail_wit_1
  simp only [array_context_eq]
  left
  pre_process
  prop_apply (naive_C_Rules.IntArray.full_Zlength a n l)
  entailer!

theorem proof_of_arr_sum_pointer_entail_wit_2 : SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_pointer_entail_wit_2 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_pointer_entail_wit_2
  simp only [array_context_eq]
  left
  pre_process
  have hlt : i < n := by
    by_contra hh
    have hi : i = n := by omega
    subst endp i
    simp only [Int.sub_self, Z.quot] at PreH1
    contradiction
  have hne : endp ≠ a + i * sizeof(INT) := by
    subst endp
    change a + n * 4 ≠ a + i * 4
    omega
  entailer!

theorem proof_of_arr_sum_pointer_entail_wit_3 : SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_pointer_entail_wit_3 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_pointer_entail_wit_3
  simp only [array_context_eq]
  left
  pre_process
  prop_apply (naive_C_Rules.IntArray.full_Zlength a n l)
  Intros
  have heq := sum_step_eq l n ret i (by omega) (by omega) (by assumption) (by assumption)
  entailer!

theorem proof_of_arr_sum_pointer_return_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_pointer_return_wit_1 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.sum_goal.arr_sum_pointer_return_wit_1
  simp only [array_context_eq]
  left
  pre_process
  have hi : i = n := by
    subst endp
    change Z.quot ((a + n * 4) - (a + i * 4)) 4 = 0 at PreH1
    rw [Z.quot_small_iff _ _ (by decide)] at PreH1
    have hnum : 0 <= (a + n * 4) - (a + i * 4) := by omega
    rw [SimpleC.SL.CommonAssertion.DerivedPredSig.AutomationHelpers.zabs_of_nonneg _ hnum] at PreH1
    change (a + n * 4) - (a + i * 4) < 4 at PreH1
    omega
  have heq := sum_at_end l n ret i (by omega) (by omega) (by omega) (by assumption)
  entailer!

end SimpleC.EE.QCP_demos_LLM.generated.sum_proof_manual
