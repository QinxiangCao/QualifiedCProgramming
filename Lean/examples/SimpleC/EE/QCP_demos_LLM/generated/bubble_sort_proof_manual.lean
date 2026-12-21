import AUXLib.MonotonicList
import SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_goal
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩


theorem slice_length (l : List Int) (lo hi : Int)
    (h : 0 <= lo ∧ lo <= hi) (he : hi <= Zlength l) :
    Zlength (sublist lo hi l) = hi-lo := by
  unfold Zlength
  rw [sublist_length lo hi l h he]
  exact Int.toNat_of_nonneg (by omega)

theorem increasing_sublist_elim (l : List Int) (lo hi i j : Int)
    (h : 0 <= lo ∧ lo <= hi) (he : hi <= Zlength l)
    (hs : increasing (sublist lo hi l)) (hij : lo <= i ∧ i <= j ∧ j < hi) :
    Znth i l 0 <= Znth j l 0 := by
  have hm := (mono_nondec_iff_increasing _).mpr hs
  have hl := slice_length l lo hi h he
  have hr := hm (i-lo) (j-lo) (by omega) (by omega) (by omega)
  rw [Znth_sublist 0 lo (i-lo) hi l h.1 (by omega),
    Znth_sublist 0 lo (j-lo) hi l h.1 (by omega)] at hr
  simpa only [Int.sub_add_cancel] using hr

theorem increasing_sublist_intro (l : List Int) (lo hi : Int)
    (h : 0 <= lo ∧ lo <= hi) (he : hi <= Zlength l)
    (hs : ∀ i j, lo <= i ∧ i <= j ∧ j < hi → Znth i l 0 <= Znth j l 0) :
    increasing (sublist lo hi l) := by
  apply (mono_nondec_iff_increasing _).mp
  intro i j hi0 hij hj
  have hl := slice_length l lo hi h he
  rw [Znth_sublist 0 lo i hi l h.1 (by omega), Znth_sublist 0 lo j hi l h.1 (by omega)]
  exact hs (i+lo) (j+lo) (by omega)

theorem increasing_length_le_one (l : List Int) (h : Zlength l <= 1) : increasing l := by
  apply (mono_nondec_iff_increasing l).mp
  intro i j hi hij hj
  have he : i = j := by omega
  rw [he]
  all_goals exact Int.le_refl _

theorem increasing_sublist_same (l : List Int) (i : Int) : increasing (sublist i i l) := by
  have he : sublist i i l = [] := by
    simp only [sublist, List.drop_take, Nat.sub_self, List.take_zero]
  rw [he]
  trivial

theorem increasing_extend_left (l : List Int) (lo hi : Int)
    (h : 0 <= lo ∧ lo < hi) (he : hi <= Zlength l)
    (hs : increasing (sublist (lo+1) hi l))
    (hb : ∀ j, lo+1 <= j ∧ j < hi → Znth lo l 0 <= Znth j l 0) :
    increasing (sublist lo hi l) := by
  apply increasing_sublist_intro l lo hi (by omega) he
  intro i j hij
  by_cases hil : i = lo
  · subst i
    by_cases hjl : j = lo
    · subst j; omega
    · exact hb j (by omega)
  · exact increasing_sublist_elim l (lo+1) hi i j (by omega) he hs (by omega)

def adjacent_swap (l : List Int) (j : Int) : List Int :=
  replace_Znth (j+1) (Znth j l 0) (replace_Znth j (Znth (j+1) l 0) l)

theorem adjacent_swap_length (l : List Int) (j : Int) : Zlength (adjacent_swap l j) = Zlength l := by
  simp only [adjacent_swap, Zlength_replace_Znth]

private theorem adjacent_swap_nat_perm (l : List Int) (j : Nat) (h : j+1 < l.length) :
    l.Perm (replace_nth (j+1) (replace_nth j l (l.getD (j+1) 0)) (l.getD j 0)) := by
  induction j generalizing l with
  | zero =>
    cases l with
    | nil => simp only [List.length_nil] at h; omega
    | cons a tail =>
      cases tail with
      | nil => simp only [List.length_cons, List.length_nil] at h; omega
      | cons b tail =>
        change (a :: b :: tail).Perm (b :: a :: tail)
        exact List.Perm.swap b a tail
  | succ j ih =>
    cases l with
    | nil => simp only [List.length_nil] at h; omega
    | cons a tail =>
      simp only [replace_nth, List.getD_cons_succ]
      exact List.Perm.cons a (ih tail (by simp only [List.length_cons] at h; omega))

theorem adjacent_swap_perm (l : List Int) (j : Int) (h : 0 <= j ∧ j+1 < Zlength l) :
    Permutation l (adjacent_swap l j) := by
  unfold adjacent_swap replace_Znth Znth
  have hj : (j+1).toNat = j.toNat+1 := by omega
  rw [hj]
  apply adjacent_swap_nat_perm
  apply Int.ofNat_lt.mp
  change Int.ofNat j.toNat + 1 < Zlength l
  have hback : Int.ofNat j.toNat = j := Int.toNat_of_nonneg h.1
  rw [hback]
  exact h.2

theorem adjacent_swap_read (l : List Int) (j k : Int)
    (hj : 0 <= j ∧ j+1 < Zlength l) (hk : 0 <= k ∧ k < Zlength l) :
    Znth k (adjacent_swap l j) 0 = if k = j then Znth (j+1) l 0 else if k = j+1 then Znth j l 0 else Znth k l 0 := by
  unfold adjacent_swap
  by_cases he : k = j
  · subst k
    rw [if_pos rfl, Znth_replace_Znth_Diff 0 _ (j+1) j _ (by simp only [Zlength_replace_Znth]; omega) (by simp only [Zlength_replace_Znth]; omega) (by omega),
      Znth_replace_Znth_Same 0 l j _ (by omega)]
  · rw [if_neg he]
    by_cases he' : k = j+1
    · subst k
      rw [if_pos rfl, Znth_replace_Znth_Same 0 _ (j+1) _ (by simp only [Zlength_replace_Znth]; omega)]
    · rw [if_neg he', Znth_replace_Znth_Diff 0 _ (j+1) k _ (by simp only [Zlength_replace_Znth]; omega) (by simp only [Zlength_replace_Znth]; omega) (by omega),
        Znth_replace_Znth_Diff 0 l j k _ (by omega) hk (by omega)]

private noncomputable abbrev proofRules : AggregateRules :=
  { naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian }
private theorem array_context_eq : proofRules.IntArray = naive_C_Rules.IntArray := rfl

theorem proof_of_bubble_sort_entail_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_goal.bubble_sort_entail_wit_1 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_goal.bubble_sort_entail_wit_1
  try simp only [array_context_eq]
  pre_process
  by_cases hn : n = 0
  · Left
    entailer!
  · Right
    have hp : Permutation l l := List.Perm.refl l
    have hs := increasing_sublist_same l n
    Exists l
    simp only [Int.sub_zero]
    entailer!
    all_goals intros; omega

theorem proof_of_bubble_sort_entail_wit_2 : SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_goal.bubble_sort_entail_wit_2 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_goal.bubble_sort_entail_wit_2
  try simp only [array_context_eq]
  left
  pre_process
  Exists a
  entailer!
  all_goals intros; omega

theorem proof_of_bubble_sort_entail_wit_3_1 : SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_goal.bubble_sort_entail_wit_3_1 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_goal.bubble_sort_entail_wit_3_1
  try simp only [array_context_eq]
  left
  pre_process
  have hj : 0 <= j ∧ j+1 < Zlength a := by omega
  have hl : Zlength (adjacent_swap a j) = n := by rw [adjacent_swap_length]; exact PreH3
  have hp : Permutation l (adjacent_swap a j) := PreH8.trans (adjacent_swap_perm a j hj)
  have hs : increasing (sublist (n-i) n (adjacent_swap a j)) := by
    apply increasing_sublist_intro _ _ _ (by omega) (by omega)
    intro p q h
    rw [adjacent_swap_read a j p hj (by omega), adjacent_swap_read a j q hj (by omega)]
    simp only [if_neg (show p ≠ j by omega), if_neg (show p ≠ j+1 by omega),
      if_neg (show q ≠ j by omega), if_neg (show q ≠ j+1 by omega)]
    exact increasing_sublist_elim a (n-i) n p q (by omega) (by omega) PreH9 h
  have hc : ∀ p q, ((0 <= p ∧ p < n-i) ∧ n-i <= q) ∧ q < n →
      Znth p (adjacent_swap a j) 0 <= Znth q (adjacent_swap a j) 0 := by
    intro p q h
    rw [adjacent_swap_read a j p hj (by omega), adjacent_swap_read a j q hj (by omega)]
    simp only [if_neg (show q ≠ j by omega), if_neg (show q ≠ j+1 by omega)]
    split
    · exact PreH10 (j+1) q (by omega)
    · split
      · exact PreH10 j q (by omega)
      · exact PreH10 p q h
  have hm : ∀ p, 0 <= p ∧ p < j+1 → Znth p (adjacent_swap a j) 0 <= Znth (j+1) (adjacent_swap a j) 0 := by
    intro p h
    rw [adjacent_swap_read a j p hj (by omega), adjacent_swap_read a j (j+1) hj (by omega)]
    simp only [if_neg (show j+1 ≠ j by omega), if_pos rfl, if_neg (show p ≠ j+1 by omega)]
    split
    · omega
    · exact PreH11 p (by omega)
  Exists (adjacent_swap a j)
  entailer!

theorem proof_of_bubble_sort_entail_wit_4 : SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_goal.bubble_sort_entail_wit_4 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_goal.bubble_sort_entail_wit_4
  try simp only [array_context_eq]
  left
  pre_process
  have hj : j = n-(i+1) := by omega
  have hs : increasing (sublist (n-(i+1)) n a) := by
    apply increasing_extend_left a (n-(i+1)) n (by omega) (by omega)
    · have he : n-(i+1)+1 = n-i := by omega
      rw [he]; exact PreH8
    · intro q hq
      exact PreH9 (n-(i+1)) q (by omega)
  have hc : ∀ p q, ((0 <= p ∧ p < n-(i+1)) ∧ n-(i+1) <= q) ∧ q < n → Znth p a 0 <= Znth q a 0 := by
    intro p q h
    by_cases hq : q = j
    · subst q; exact PreH10 p (by omega)
    · exact PreH9 p q (by omega)
  Exists a
  entailer!
  letI : CEnv := bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  exact SimpleC.SL.StoreAux.StoreLibSig.store_bytes_Z_undef_store_bytes SacContext.endian SacContext.rules &("j") 4 j

theorem proof_of_bubble_sort_return_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_goal.bubble_sort_return_wit_1 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_goal.bubble_sort_return_wit_1
  try simp only [array_context_eq]
  left
  pre_process
  have hs := increasing_length_le_one l (by omega)
  have hp : Permutation l l := List.Perm.refl l
  Exists l
  entailer!

theorem proof_of_bubble_sort_return_wit_2 : SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_goal.bubble_sort_return_wit_2 := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_goal.bubble_sort_return_wit_2
  try simp only [array_context_eq]
  left
  pre_process
  have he : n-i = 1 := by omega
  have hs : increasing a := by
    rw [← sublist_self a n PreH3.symm]
    apply increasing_extend_left a 0 n (by omega) (by omega)
    · simpa only [he] using PreH7
    · intro q hq
      exact PreH8 0 q (by omega)
  Exists a
  entailer!

theorem proof_of_bubble_sort_alter_entail_wit_2_normal : SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_goal.bubble_sort_alter_entail_wit_2_normal := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_goal.bubble_sort_alter_entail_wit_2_normal
  try simp only [array_context_eq]
  left
  pre_process
  have hp : Permutation l l := List.Perm.refl l
  have hs := increasing_sublist_same l n
  Exists l
  simp only [Int.sub_zero]
  entailer!
  all_goals intros; omega

theorem proof_of_bubble_sort_alter_entail_wit_3_normal : SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_goal.bubble_sort_alter_entail_wit_3_normal := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_goal.bubble_sort_alter_entail_wit_3_normal
  try simp only [array_context_eq]
  left
  pre_process
  Exists a
  entailer!
  all_goals intros; omega

theorem proof_of_bubble_sort_alter_entail_wit_4_1_normal : SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_goal.bubble_sort_alter_entail_wit_4_1_normal := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_goal.bubble_sort_alter_entail_wit_4_1_normal
  try simp only [array_context_eq]
  left
  pre_process
  have hj : 0 <= j ∧ j+1 < Zlength a_2 := by omega
  have hl : Zlength (adjacent_swap a_2 j) = n := by rw [adjacent_swap_length]; exact PreH3
  have hp : Permutation l (adjacent_swap a_2 j) := PreH8.trans (adjacent_swap_perm a_2 j hj)
  have hs : increasing (sublist (n-i_2) n (adjacent_swap a_2 j)) := by
    apply increasing_sublist_intro _ _ _ (by omega) (by omega)
    intro p q h
    rw [adjacent_swap_read a_2 j p hj (by omega), adjacent_swap_read a_2 j q hj (by omega)]
    simp only [if_neg (show p ≠ j by omega), if_neg (show p ≠ j+1 by omega),
      if_neg (show q ≠ j by omega), if_neg (show q ≠ j+1 by omega)]
    exact increasing_sublist_elim a_2 (n-i_2) n p q (by omega) (by omega) PreH9 h
  have hc : ∀ p q, ((0 <= p ∧ p < n-i_2) ∧ n-i_2 <= q) ∧ q < n →
      Znth p (adjacent_swap a_2 j) 0 <= Znth q (adjacent_swap a_2 j) 0 := by
    intro p q h
    rw [adjacent_swap_read a_2 j p hj (by omega), adjacent_swap_read a_2 j q hj (by omega)]
    simp only [if_neg (show q ≠ j by omega), if_neg (show q ≠ j+1 by omega)]
    split
    · exact PreH10 (j+1) q (by omega)
    · split
      · exact PreH10 j q (by omega)
      · exact PreH10 p q h
  have hm : ∀ p, 0 <= p ∧ p < j+1 → Znth p (adjacent_swap a_2 j) 0 <= Znth (j+1) (adjacent_swap a_2 j) 0 := by
    intro p h
    rw [adjacent_swap_read a_2 j p hj (by omega), adjacent_swap_read a_2 j (j+1) hj (by omega)]
    simp only [if_neg (show j+1 ≠ j by omega), if_pos rfl, if_neg (show p ≠ j+1 by omega)]
    split
    · omega
    · exact PreH11 p (by omega)
  Exists (adjacent_swap a_2 j)
  entailer!

theorem proof_of_bubble_sort_alter_entail_wit_5_normal : SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_goal.bubble_sort_alter_entail_wit_5_normal := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_goal.bubble_sort_alter_entail_wit_5_normal
  try simp only [array_context_eq]
  left
  pre_process
  have hj : j = n-(i_2+1) := by omega
  have hs : increasing (sublist (n-(i_2+1)) n a_2) := by
    apply increasing_extend_left a_2 (n-(i_2+1)) n (by omega) (by omega)
    · have he : n-(i_2+1)+1 = n-i_2 := by omega
      rw [he]; exact PreH8
    · intro q hq
      exact PreH9 (n-(i_2+1)) q (by omega)
  have hc : ∀ p q, ((0 <= p ∧ p < n-(i_2+1)) ∧ n-(i_2+1) <= q) ∧ q < n → Znth p a_2 0 <= Znth q a_2 0 := by
    intro p q h
    by_cases hq : q = j
    · subst q; exact PreH10 p (by omega)
    · exact PreH9 p q (by omega)
  Exists a_2
  entailer!
  letI : CEnv := bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  exact SimpleC.SL.StoreAux.StoreLibSig.store_bytes_Z_undef_store_bytes SacContext.endian SacContext.rules &("j") 4 j

theorem proof_of_bubble_sort_alter_return_wit_1_zero : SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_goal.bubble_sort_alter_return_wit_1_zero := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_goal.bubble_sort_alter_return_wit_1_zero
  try simp only [array_context_eq]
  left
  pre_process
  have hs := increasing_length_le_one l (by omega)
  have hp : Permutation l l := List.Perm.refl l
  Exists l
  entailer!

theorem proof_of_bubble_sort_alter_return_wit_2_normal : SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_goal.bubble_sort_alter_return_wit_2_normal := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_goal.bubble_sort_alter_return_wit_2_normal
  try simp only [array_context_eq]
  left
  pre_process
  have he : n-i = 1 := by omega
  have hs : increasing a := by
    rw [← sublist_self a n PreH3.symm]
    apply increasing_extend_left a 0 n (by omega) (by omega)
    · simpa only [he] using PreH7
    · intro q hq
      exact PreH8 0 q (by omega)
  Exists a
  entailer!

theorem proof_of_bubble_sort_alter1_entail_wit_2_normal : SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_goal.bubble_sort_alter1_entail_wit_2_normal := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_goal.bubble_sort_alter1_entail_wit_2_normal
  try simp only [array_context_eq]
  left
  pre_process
  have hp : Permutation l l := List.Perm.refl l
  have hs := increasing_sublist_same l n
  Exists l
  simp only [Int.sub_zero]
  entailer!
  all_goals intros; omega

theorem proof_of_bubble_sort_alter1_entail_wit_3_normal : SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_goal.bubble_sort_alter1_entail_wit_3_normal := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_goal.bubble_sort_alter1_entail_wit_3_normal
  try simp only [array_context_eq]
  left
  pre_process
  Exists a
  entailer!
  all_goals intros; omega

theorem proof_of_bubble_sort_alter1_entail_wit_4_1_normal : SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_goal.bubble_sort_alter1_entail_wit_4_1_normal := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_goal.bubble_sort_alter1_entail_wit_4_1_normal
  try simp only [array_context_eq]
  left
  pre_process
  have hj : 0 <= j ∧ j+1 < Zlength a_2 := by omega
  have hl : Zlength (adjacent_swap a_2 j) = n := by rw [adjacent_swap_length]; exact PreH3
  have hp : Permutation l (adjacent_swap a_2 j) := PreH8.trans (adjacent_swap_perm a_2 j hj)
  have hs : increasing (sublist (n-i_2) n (adjacent_swap a_2 j)) := by
    apply increasing_sublist_intro _ _ _ (by omega) (by omega)
    intro p q h
    rw [adjacent_swap_read a_2 j p hj (by omega), adjacent_swap_read a_2 j q hj (by omega)]
    simp only [if_neg (show p ≠ j by omega), if_neg (show p ≠ j+1 by omega),
      if_neg (show q ≠ j by omega), if_neg (show q ≠ j+1 by omega)]
    exact increasing_sublist_elim a_2 (n-i_2) n p q (by omega) (by omega) PreH9 h
  have hc : ∀ p q, ((0 <= p ∧ p < n-i_2) ∧ n-i_2 <= q) ∧ q < n →
      Znth p (adjacent_swap a_2 j) 0 <= Znth q (adjacent_swap a_2 j) 0 := by
    intro p q h
    rw [adjacent_swap_read a_2 j p hj (by omega), adjacent_swap_read a_2 j q hj (by omega)]
    simp only [if_neg (show q ≠ j by omega), if_neg (show q ≠ j+1 by omega)]
    split
    · exact PreH10 (j+1) q (by omega)
    · split
      · exact PreH10 j q (by omega)
      · exact PreH10 p q h
  have hm : ∀ p, 0 <= p ∧ p < j+1 → Znth p (adjacent_swap a_2 j) 0 <= Znth (j+1) (adjacent_swap a_2 j) 0 := by
    intro p h
    rw [adjacent_swap_read a_2 j p hj (by omega), adjacent_swap_read a_2 j (j+1) hj (by omega)]
    simp only [if_neg (show j+1 ≠ j by omega), if_pos rfl, if_neg (show p ≠ j+1 by omega)]
    split
    · omega
    · exact PreH11 p (by omega)
  Exists (adjacent_swap a_2 j)
  entailer!

theorem proof_of_bubble_sort_alter1_entail_wit_5_normal : SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_goal.bubble_sort_alter1_entail_wit_5_normal := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_goal.bubble_sort_alter1_entail_wit_5_normal
  try simp only [array_context_eq]
  left
  pre_process
  have hj : j = n-(i_2+1) := by omega
  have hs : increasing (sublist (n-(i_2+1)) n a_2) := by
    apply increasing_extend_left a_2 (n-(i_2+1)) n (by omega) (by omega)
    · have he : n-(i_2+1)+1 = n-i_2 := by omega
      rw [he]; exact PreH8
    · intro q hq
      exact PreH9 (n-(i_2+1)) q (by omega)
  have hc : ∀ p q, ((0 <= p ∧ p < n-(i_2+1)) ∧ n-(i_2+1) <= q) ∧ q < n → Znth p a_2 0 <= Znth q a_2 0 := by
    intro p q h
    by_cases hq : q = j
    · subst q; exact PreH10 p (by omega)
    · exact PreH9 p q (by omega)
  Exists a_2
  entailer!
  letI : CEnv := bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  exact SimpleC.SL.StoreAux.StoreLibSig.store_bytes_Z_undef_store_bytes SacContext.endian SacContext.rules &("j") 4 j

theorem proof_of_bubble_sort_alter1_return_wit_1_zero : SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_goal.bubble_sort_alter1_return_wit_1_zero := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_goal.bubble_sort_alter1_return_wit_1_zero
  try simp only [array_context_eq]
  left
  pre_process
  have hs := increasing_length_le_one l (by omega)
  have hp : Permutation l l := List.Perm.refl l
  Exists l
  entailer!

theorem proof_of_bubble_sort_alter1_return_wit_2_normal : SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_goal.bubble_sort_alter1_return_wit_2_normal := by
  unfold SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_goal.bubble_sort_alter1_return_wit_2_normal
  try simp only [array_context_eq]
  left
  pre_process
  have he : n-i = 1 := by omega
  have hs : increasing a := by
    rw [← sublist_self a n PreH3.symm]
    apply increasing_extend_left a 0 n (by omega) (by omega)
    · simpa only [he] using PreH7
    · intro q hq
      exact PreH8 0 q (by omega)
  Exists a
  entailer!

theorem proof_of_bubble_sort_entail_wit_3_2 : SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_goal.bubble_sort_entail_wit_3_2 := by
  left
  pre_process
  have hm : ∀ p, 0 <= p ∧ p < j+1 → Znth p a 0 <= Znth (j+1) a 0 := by
    intro p hp
    by_cases he : p = j
    · subst p; exact PreH1
    · have hb := PreH11 p (by omega)
      omega
  Exists a
  entailer!

theorem proof_of_bubble_sort_alter_entail_wit_4_2_normal : SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_goal.bubble_sort_alter_entail_wit_4_2_normal := by
  left
  pre_process
  have hm : ∀ p, 0 <= p ∧ p < j+1 → Znth p a_2 0 <= Znth (j+1) a_2 0 := by
    intro p hp
    by_cases he : p = j
    · subst p; exact PreH1
    · have hb := PreH11 p (by omega)
      omega
  Exists a_2
  entailer!

theorem proof_of_bubble_sort_alter1_entail_wit_4_2_normal : SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_goal.bubble_sort_alter1_entail_wit_4_2_normal := by
  left
  pre_process
  have hm : ∀ p, 0 <= p ∧ p < j+1 → Znth p a_2 0 <= Znth (j+1) a_2 0 := by
    intro p hp
    by_cases he : p = j
    · subst p; exact PreH1
    · have hb := PreH11 p (by omega)
      omega
  Exists a_2
  entailer!

theorem proof_of_bubble_sort_safety_wit_21 : SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_goal.bubble_sort_safety_wit_21 := by
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro l arr n a i j PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10
  prop_apply (naive_C_Rules.store_int_range (&("n")) n)
  Intros_p hn
  have hnmax : n ≤ INT_MAX := hn.2
  split_pures <;> dump_pre_spatial <;> simp only [INT_MIN, INT_MAX] at hnmax ⊢ <;> omega

end SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_proof_manual
