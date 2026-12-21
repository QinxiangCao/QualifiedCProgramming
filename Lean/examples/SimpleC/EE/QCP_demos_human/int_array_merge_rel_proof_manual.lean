import SimpleC.EE.QCP_demos_human.int_array_merge_rel_goal

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.QCP_demos_human.int_array_merge_rel_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
open SimpleC.EE.QCP_demos_LLM.int_array_merge_rel_lib

open MonadLib MonadLib.StateRelMonad MonadLib.Examples.mergesort
open scoped MonadNotation StateRelMonadNotation
private noncomputable abbrev intArray := naive_C_Rules.IntArray
private noncomputable abbrev proofRules : AggregateRules := { naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian }
private theorem array_context_eq : proofRules.IntArray = naive_C_Rules.IntArray := rfl


theorem proof_of_merge_entail_wit_1 : SimpleC.EE.QCP_demos_human.int_array_merge_rel_goal.merge_entail_wit_1 := by
  unfold SimpleC.EE.QCP_demos_human.int_array_merge_rel_goal.merge_entail_wit_1
  try simp only [array_context_eq]
  left
  pre_process
  Exists s1 s2 ([] : List Int) ([] : List Int) ([] : List Int) l0
  entailer!
  rel_rw [intArray.seg_empty, intArray.seg_empty, intArray.seg_empty]
  entailer!

theorem proof_of_merge_entail_wit_2_1 : SimpleC.EE.QCP_demos_human.int_array_merge_rel_goal.merge_entail_wit_2_1 := by
  unfold SimpleC.EE.QCP_demos_human.int_array_merge_rel_goal.merge_entail_wit_2_1
  try simp only [array_context_eq]
  left
  pre_process
  simp only [Int.sub_self] at *
  prop_apply (intArray.seg_length arr i (q + 1) l1)
  Intros
  have hlen1 : Int.ofNat l1.length = q + 1 - i := by assumption
  cases l1 with
  | nil => simp at hlen1; omega
  | cons z l1_tail =>
    simp only [Znth0_cons] at *
    prop_apply (intArray.seg_length ret k (r + 1)
      (replace_Znth 0 z l6))
    Intros
    have hlen6 : Int.ofNat (replace_Znth 0 z l6).length =
        r + 1 - k := by assumption
    cases l6 with
    | nil => simp [replace_Znth, replace_nth] at hlen6; omega
    | cons z0 l6_tail =>
      simp only [replace_Znth] at *
      sep_apply (intArray.seg_unfold ret k (r + 1) l6_tail z)
      sep_apply (intArray.seg_unfold arr i (q + 1) l1_tail z)
      sep_apply (intArray.seg_single arr i z)
      sep_apply (intArray.seg_single ret k z)
      sep_apply (intArray.seg_merge_to_seg arr p i
        (i + 1) l4 [z] (by omega))
      sep_apply (intArray.seg_merge_to_seg ret p k
        (k + 1) l3 [z] (by omega))
      prop_apply (intArray.seg_length arr j (r + 1) l2)
      Exists l1_tail l2 (l3 ++ [z]) (l4 ++ [z]) l5 l6_tail
      entailer!
      have hlen2 : Int.ofNat l2.length = r + 1 - j := by assumption
      unfold merge_from_mid_rel at PreH4 ⊢
      rw [StateRelMonad.program_eq_of_equiv
        (repeat_break_unfold merge_body (z :: l1_tail, l2, l3))] at PreH4
      dsimp only at PreH4
      state_prove_by_one_abs_step
        (.by_continue (l1_tail, l2, l3 ++ [z]))
      cases l2 with
      | nil => simp at hlen2; omega
      | cons y ys =>
        simp only [merge_body, Znth0_cons] at *
        state_abs_choice_left
        state_abs_test_step
        · omega
        · state_abs_ret_step

theorem proof_of_merge_entail_wit_2_2 : SimpleC.EE.QCP_demos_human.int_array_merge_rel_goal.merge_entail_wit_2_2 := by
  unfold SimpleC.EE.QCP_demos_human.int_array_merge_rel_goal.merge_entail_wit_2_2
  try simp only [array_context_eq]
  left
  pre_process
  simp only [Int.sub_self] at *
  prop_apply (intArray.seg_length arr j (r + 1) l2)
  Intros
  have hlen2 : Int.ofNat l2.length = r + 1 - j := by assumption
  cases l2 with
  | nil => simp at hlen2; omega
  | cons z l2_tail =>
    simp only [Znth0_cons] at *
    prop_apply (intArray.seg_length ret k (r + 1)
      (replace_Znth 0 z l6))
    Intros
    have hlen6 : Int.ofNat (replace_Znth 0 z l6).length =
        r + 1 - k := by assumption
    cases l6 with
    | nil => simp [replace_Znth, replace_nth] at hlen6; omega
    | cons z0 l6_tail =>
      simp only [replace_Znth] at *
      sep_apply (intArray.seg_unfold ret k (r + 1) l6_tail z)
      sep_apply (intArray.seg_unfold arr j (r + 1) l2_tail z)
      sep_apply (intArray.seg_single arr j z)
      sep_apply (intArray.seg_single ret k z)
      sep_apply (intArray.seg_merge_to_seg arr (q + 1) j
        (j + 1) l5 [z] (by omega))
      sep_apply (intArray.seg_merge_to_seg ret p k
        (k + 1) l3 [z] (by omega))
      prop_apply (intArray.seg_length arr i (q + 1) l1)
      Exists l1 l2_tail (l3 ++ [z]) l4 (l5 ++ [z]) l6_tail
      entailer!
      have hlen1 : Int.ofNat l1.length = q + 1 - i := by assumption
      unfold merge_from_mid_rel at PreH4 ⊢
      rw [StateRelMonad.program_eq_of_equiv
        (repeat_break_unfold merge_body (l1, z :: l2_tail, l3))] at PreH4
      dsimp only at PreH4
      state_prove_by_one_abs_step
        (.by_continue (l1, l2_tail, l3 ++ [z]))
      cases l1 with
      | nil => simp at hlen1; omega
      | cons x xs =>
        simp only [merge_body, Znth0_cons] at *
        state_abs_choice_right
        state_abs_test_step
        · omega
        · state_abs_ret_step

theorem proof_of_merge_entail_wit_3_1 : SimpleC.EE.QCP_demos_human.int_array_merge_rel_goal.merge_entail_wit_3_1 := by
  unfold SimpleC.EE.QCP_demos_human.int_array_merge_rel_goal.merge_entail_wit_3_1
  try simp only [array_context_eq]
  pre_process
  Left
  Exists l1 l2 l3 l4 l5 l6
  prop_apply (intArray.seg_length arr i (q + 1) l1)
  Intros
  have hi : i = q + 1 := by
    have hlen : Int.ofNat l1.length = q + 1 - i := by assumption
    have hnonneg : 0 <= Int.ofNat l1.length := Int.natCast_nonneg _
    omega
  entailer!

theorem proof_of_merge_entail_wit_3_2 : SimpleC.EE.QCP_demos_human.int_array_merge_rel_goal.merge_entail_wit_3_2 := by
  unfold SimpleC.EE.QCP_demos_human.int_array_merge_rel_goal.merge_entail_wit_3_2
  try simp only [array_context_eq]
  left
  pre_process
  Exists l1 l2 l3 l4 l5 l6
  prop_apply (intArray.seg_length arr j (r + 1) l2)
  Intros
  have hj : j = r + 1 := by
    have hlen : Int.ofNat l2.length = r + 1 - j := by assumption
    have hnonneg : 0 <= Int.ofNat l2.length := Int.natCast_nonneg _
    omega
  entailer!

theorem proof_of_merge_entail_wit_4 : SimpleC.EE.QCP_demos_human.int_array_merge_rel_goal.merge_entail_wit_4 := by
  unfold SimpleC.EE.QCP_demos_human.int_array_merge_rel_goal.merge_entail_wit_4
  try simp only [array_context_eq]
  pre_process
  simp only [Int.sub_self] at *
  prop_apply (intArray.seg_length arr i (q + 1) l1)
  Intros
  have hlen1 : Int.ofNat l1.length = q + 1 - i := by assumption
  cases l1 with
  | nil => simp at hlen1; omega
  | cons z l1_tail =>
    simp only [Znth0_cons] at *
    prop_apply (intArray.seg_length ret k (r + 1)
      (replace_Znth 0 z l6))
    Intros
    have hlen6 : Int.ofNat (replace_Znth 0 z l6).length =
        r + 1 - k := by assumption
    cases l6 with
    | nil => simp [replace_Znth, replace_nth] at hlen6; omega
    | cons z0 l6_tail =>
      simp only [replace_Znth] at *
      sep_apply (intArray.seg_unfold ret k (r + 1) l6_tail z)
      sep_apply (intArray.seg_unfold arr i (q + 1) l1_tail z)
      sep_apply (intArray.seg_single arr i z)
      sep_apply (intArray.seg_single ret k z)
      sep_apply (intArray.seg_merge_to_seg arr p i
        (i + 1) l4 [z] (by omega))
      sep_apply (intArray.seg_merge_to_seg ret p k
        (k + 1) l3 [z] (by omega))
      prop_apply (intArray.seg_length arr j (r + 1) l2)
      Right
      Exists l1_tail l2 (l3 ++ [z]) (l4 ++ [z]) l5 l6_tail
      entailer!
      have hlen2 : Int.ofNat l2.length = r + 1 - j := by assumption
      have hj : r + 1 - j = 0 := by omega
      cases l2 with
      | cons y ys => simp at hlen2; omega
      | nil =>
        unfold merge_from_mid_rel at PreH2 ⊢
        rw [StateRelMonad.program_eq_of_equiv
          (repeat_break_unfold merge_body (z :: l1_tail, [], l3))] at PreH2
        rw [StateRelMonad.program_eq_of_equiv
          (repeat_break_unfold merge_body
            (l1_tail, [], l3 ++ [z]))]
        dsimp only at PreH2 ⊢
        cases l1_tail with
        | nil =>
          simp only [merge_body, List.append_nil, List.cons_append, List.append_assoc] at PreH2 ⊢
          exact PreH2
        | cons x xs =>
          simp only [merge_body, List.append_nil, List.cons_append, List.append_assoc] at PreH2 ⊢
          exact PreH2

theorem proof_of_merge_entail_wit_5_1 : SimpleC.EE.QCP_demos_human.int_array_merge_rel_goal.merge_entail_wit_5_1 := by
  unfold SimpleC.EE.QCP_demos_human.int_array_merge_rel_goal.merge_entail_wit_5_1
  try simp only [array_context_eq]
  left
  pre_process
  prop_apply (intArray.seg_length arr i (q + 1) l1)
  Intros
  cases l1 with
  | nil =>
      Exists l2 l3 l4 l5 l6
      rel_rw [intArray.seg_empty]
      entailer!
  | cons z zs =>
      have hlen : Int.ofNat (z :: zs).length = q + 1 - i := by
        assumption
      simp at hlen
      omega

theorem proof_of_merge_entail_wit_5_2 : SimpleC.EE.QCP_demos_human.int_array_merge_rel_goal.merge_entail_wit_5_2 := by
  unfold SimpleC.EE.QCP_demos_human.int_array_merge_rel_goal.merge_entail_wit_5_2
  try simp only [array_context_eq]
  left
  pre_process
  prop_apply (intArray.seg_length arr i (q + 1) l1)
  Intros
  cases l1 with
  | nil =>
      Exists l2 l3 l4 l5 l6
      rel_rw [intArray.seg_empty]
      entailer!
  | cons z zs =>
      have hlen : Int.ofNat (z :: zs).length = q + 1 - i := by
        assumption
      simp at hlen
      omega

theorem proof_of_merge_entail_wit_6 : SimpleC.EE.QCP_demos_human.int_array_merge_rel_goal.merge_entail_wit_6 := by
  unfold SimpleC.EE.QCP_demos_human.int_array_merge_rel_goal.merge_entail_wit_6
  try simp only [array_context_eq]
  left
  pre_process
  simp only [Int.sub_self] at *
  prop_apply (intArray.seg_length arr j (r + 1) l2)
  Intros
  have hlen2 : Int.ofNat l2.length = r + 1 - j := by assumption
  cases l2 with
  | nil => simp at hlen2; omega
  | cons z l2_tail =>
    simp only [Znth0_cons] at *
    prop_apply (intArray.seg_length ret k (r + 1)
      (replace_Znth 0 z l6))
    Intros
    have hlen6 : Int.ofNat (replace_Znth 0 z l6).length =
        r + 1 - k := by assumption
    cases l6 with
    | nil => simp [replace_Znth, replace_nth] at hlen6; omega
    | cons z0 l6_tail =>
      simp only [replace_Znth] at *
      sep_apply (intArray.seg_unfold ret k (r + 1) l6_tail z)
      sep_apply (intArray.seg_unfold arr j (r + 1) l2_tail z)
      sep_apply (intArray.seg_single arr j z)
      sep_apply (intArray.seg_single ret k z)
      sep_apply (intArray.seg_merge_to_seg arr (q + 1) j
        (j + 1) l5 [z] (by omega))
      sep_apply (intArray.seg_merge_to_seg ret p k
        (k + 1) l3 [z] (by omega))
      Exists l2_tail (l3 ++ [z]) l4 (l5 ++ [z]) l6_tail
      entailer!
      unfold merge_from_mid_rel at PreH2 ⊢
      rw [StateRelMonad.program_eq_of_equiv
        (repeat_break_unfold merge_body ([], z :: l2_tail, l3))] at PreH2
      rw [StateRelMonad.program_eq_of_equiv
        (repeat_break_unfold merge_body
          ([], l2_tail, l3 ++ [z]))]
      dsimp only at PreH2 ⊢
      simp only [merge_body, List.append_nil, List.cons_append, List.append_assoc] at PreH2 ⊢
      exact PreH2

theorem proof_of_merge_return_wit_1 : SimpleC.EE.QCP_demos_human.int_array_merge_rel_goal.merge_return_wit_1 := by
  unfold SimpleC.EE.QCP_demos_human.int_array_merge_rel_goal.merge_return_wit_1
  try simp only [array_context_eq]
  left
  pre_process
  subst i
  prop_apply (intArray.seg_length arr j (r + 1) l2)
  Intros
  have hlen2 : Int.ofNat l2.length = r + 1 - j := by assumption
  cases l2 with
  | cons z zs => simp at hlen2; omega
  | nil =>
    simp at hlen2
    have hj : j = r + 1 := by omega
    subst j
    have hk : k = r + 1 := by omega
    rw [hk] at *
    prop_apply (intArray.seg_length ret (r + 1) (r + 1) l6)
    Intros
    have hlen6 : Int.ofNat l6.length = 0 := by omega
    cases l6 with
    | cons z zs => simp at hlen6; omega
    | nil =>
      rel_rw [intArray.seg_empty, intArray.seg_empty]
      Intros
      sep_apply (intArray.seg_merge_to_seg arr p (q + 1)
        (r + 1) l4 l5 (by omega))
      Exists l3 (l4 ++ l5)
      entailer!
      unfold merge_from_mid_rel at PreH2
      rw [StateRelMonad.program_eq_of_equiv
        (repeat_break_unfold merge_body ([], [], l3))] at PreH2
      dsimp only at PreH2
      rw [← List.append_nil l3]
      state_prove_by_one_abs_step (.by_break (l3 ++ []))
      simp only [merge_body]
      state_abs_ret_step

theorem proof_of_mergeSort_safety_wit_1 : SimpleC.EE.QCP_demos_human.int_array_merge_rel_goal.mergeSort_safety_wit_1 := by
  unfold SimpleC.EE.QCP_demos_human.int_array_merge_rel_goal.mergeSort_safety_wit_1
  try simp only [array_context_eq]
  left
  pre_process
  have hdiff : 0 < r - l := by omega
  have hq0 : 0 <= Z.quot (r - l) 2 :=
    Z.quot_pos (r - l) 2 (by omega) (by omega)
  have hqLt : Z.quot (r - l) 2 < r - l := by
    apply Z.quot_lt_upper_bound
    · omega
    · omega
    · omega
  simp only [INT_MIN, INT_MAX] at *
  entailer!

theorem proof_of_mergeSort_entail_wit_1 : SimpleC.EE.QCP_demos_human.int_array_merge_rel_goal.mergeSort_entail_wit_1 := by
  unfold SimpleC.EE.QCP_demos_human.int_array_merge_rel_goal.mergeSort_entail_wit_1
  try simp only [array_context_eq]
  left
  pre_process
  have hdiff : 0 < r - l := by omega
  have hq0 : 0 <= Z.quot (r - l) 2 :=
    Z.quot_pos (r - l) 2 (by omega) (by omega)
  have hqLt : Z.quot (r - l) 2 < r - l := by
    apply Z.quot_lt_upper_bound
    · omega
    · omega
    · omega
  prop_apply (intArray.seg_Zlength arr l (r + 1)
    s1)
  Intros
  sep_apply (intArray.seg_split_to_seg arr l
    (l + Z.quot (r - l) 2 + 1) (r + 1)
    s1 (by omega))
  sep_apply (intArray.seg_split_to_seg ret l
    (l + Z.quot (r - l) 2 + 1) (r + 1)
    s1 (by omega))
  have hsplitIndex :
      l + Z.quot (r - l) 2 + 1 - l =
        Z.quot (r - l) 2 + 1 := by omega
  rw [hsplitIndex]
  Exists (sublist 0 (Z.quot (r - l) 2 + 1)
      s1)
    (sublist (Z.quot (r - l) 2 + 1)
      (r + 1 - l) s1)
  entailer!
  have hrightLen : Zlength
      (sublist (Z.quot (r - l) 2 + 1)
        (r + 1 - l) s1) =
      (r - l) - Z.quot (r - l) 2 := by
    unfold Zlength
    rw [AUXLib.sublist_length]
    · change ((r + 1 - l -
        (Z.quot (r - l) 2 + 1)).toNat : Int) = _
      rw [Int.toNat_of_nonneg (by omega)]
      omega
    · omega
    · omega
  generalize hright :
      sublist (Z.quot (r - l) 2 + 1)
        (r + 1 - l) s1 = tail at hrightLen
  cases tail with
  | nil => simp at hrightLen; omega
  | cons z ltail =>
    unfold gmergesortrec_loc1
    rw [StateRelMonad.program_eq_of_equiv
      (gmergesortrec_unfold s1)] at PreH2
    simp only [gmergesortrec_f] at PreH2
    have hlong : 2 <= r + 1 - l := by omega
    state_safe_choice_r PreH2 <;> try exact hlong
    state_prove_by_one_abs_step
      (sublist 0 (Z.quot (r - l) 2 + 1)
        s1, z :: ltail)
    apply StateRelMonad.hseval_stateless_ret
    unfold ext_split
    dsimp only
    rw [← hright]
    rw [← AUXLib.sublist_split]
    · rw [sublist_self]
      omega
    · omega
    · constructor <;> omega

theorem proof_of_mergeSort_entail_wit_2 : SimpleC.EE.QCP_demos_human.int_array_merge_rel_goal.mergeSort_entail_wit_2 := by
  unfold SimpleC.EE.QCP_demos_human.int_array_merge_rel_goal.mergeSort_entail_wit_2
  try simp only [array_context_eq]
  left
  pre_process
  Exists l1 l2 l2_2
  entailer!

theorem proof_of_mergeSort_entail_wit_3 : SimpleC.EE.QCP_demos_human.int_array_merge_rel_goal.mergeSort_entail_wit_3 := by
  unfold SimpleC.EE.QCP_demos_human.int_array_merge_rel_goal.mergeSort_entail_wit_3
  try simp only [array_context_eq]
  left
  pre_process
  Exists l1 l1_2 (l3 ++ l2)
  entailer!
  prop_apply (intArray.seg_length ret (m + 1) (r + 1) l2)
  prop_apply (intArray.seg_length ret l (m + 1) l3)
  Intros
  exact intArray.seg_merge_to_seg ret l (m + 1)
    (r + 1) l3 l2 (by omega)

theorem proof_of_mergeSort_return_wit_2 : SimpleC.EE.QCP_demos_human.int_array_merge_rel_goal.mergeSort_return_wit_2 := by
  unfold SimpleC.EE.QCP_demos_human.int_array_merge_rel_goal.mergeSort_return_wit_2
  try simp only [array_context_eq]
  left
  pre_process
  prop_apply (intArray.seg_length arr l (r + 1)
    s1)
  Intros
  Exists s1 s1
  entailer!
  have hlen : Int.ofNat s1.length =
      r + 1 - l := by assumption
  cases s1 with
  | nil => simp at hlen; omega
  | cons z tail =>
    cases tail with
    | cons y ys => simp at hlen; omega
    | nil =>
      rw [StateRelMonad.program_eq_of_equiv
        (gmergesortrec_unfold [z])] at PreH2
      simp only [gmergesortrec_f] at PreH2
      state_safe_choice_l PreH2
      apply highstependret_derive (c1 := ext_sort [z])
        (P' := fun _ => MonadLib.StateRelMonad.ATrue)
      · apply StateRelMonad.hseval_stateless_ret
        unfold ext_sort
        exact ⟨List.Perm.refl _, trivial⟩
      · exact PreH2

theorem proof_of_mergeSort_low_level_spec_entail_low_level_spec_aux : SimpleC.EE.QCP_demos_human.int_array_merge_rel_goal.mergeSort_low_level_spec_entail_low_level_spec_aux := by
  pre_process
  rcases StateRelMonad.safeExec_bind (gmergesortrec l0) c MonadLib.StateRelMonad.ATrue X (by assumption) with ⟨X', hsort, hcontinue⟩
  Exists l0 X'
  entailer!
  apply Automation.apply_sepcon_adjoint_rule
  Intros s2 s3
  Exists s2 s3
  entailer_with (exact hcontinue MonadLib.StateRelMonad.ATrue s2 (by assumption))

end SimpleC.EE.QCP_demos_human.int_array_merge_rel_proof_manual
