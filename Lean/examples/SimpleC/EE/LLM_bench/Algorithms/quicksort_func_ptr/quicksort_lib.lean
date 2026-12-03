import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_swap_index.quicksort_lib

namespace SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_lib

open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.CommonAssertion SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩

export SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_swap_index.quicksort_lib
  (same_outside_range partitioned_at range_nondecreasing increasing)

/- The sign of the returned integer encodes the natural order of x and y;
   this is the same three-way relation as the Rocq case library. -/
def int_comparison (x y result : Int) : Prop :=
  (x < y ∧ result < 0) ∨ (x = y ∧ result = 0) ∨ (x > y ∧ result > 0)

/- A registered two-integer callback preserves its empty heap and every frame.
   The function environment resource is retained across loops and recursion. -/
noncomputable def int_compare_spec (cmp : Int) : SimpleC.SL.FunAssertion.Assertion :=
  naive_C_Rules.func_ptr_spec cmp (fun F =>
    naive_C_Rules.HoareFun
      ([CT_basic (CT_int Signed I32), CT_basic (CT_int Signed I32)], CT_basic (CT_int Signed I32))
      (fun _ => emp)
      (fun (x, y) result => “ int_comparison x y result ” && emp)
      F)

end SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_lib

namespace SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr
export quicksort_lib
  (same_outside_range partitioned_at range_nondecreasing increasing int_comparison int_compare_spec)
end SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr

open AUXLib SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_swap_index.quicksort_lib in
theorem sublist_at__partition_transition (P : Int → Prop) (xs : List Int) (lo hi k : Int)
    (hlo : 0 ≤ lo) (hhi : hi ≤ Zlength xs) (hk : lo ≤ k ∧ k < hi)
    (hp : Forall P (sublist lo hi xs)) : P (Znth k xs 0) := by
  have hlen : Zlength (sublist lo hi xs) = hi - lo :=
    ListLib.Zlength_sublist lo hi xs (by omega) hhi
  have h := lomuto_Forall_Znth P (sublist lo hi xs) (k - lo) 0 hp
    (by rw [hlen]; omega)
  rw [Znth_sublist 0 lo (k - lo) hi xs hlo (by omega)] at h
  simpa only [Int.sub_add_cancel] using h


open AUXLib SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_swap_index.quicksort_lib in
theorem read_swap__partition_transition (xs : List Int) (a j k : Int)
    (ha : 0 ≤ a ∧ a < Zlength xs) (hj : 0 ≤ j ∧ j < Zlength xs)
    (hk : 0 ≤ k ∧ k < Zlength xs) :
    Znth k (replace_Znth j (Znth a xs 0) (replace_Znth a (Znth j xs 0) xs)) 0 =
      if k = j then Znth a xs 0 else if k = a then Znth j xs 0 else Znth k xs 0 := by
  by_cases hkj : k = j
  · subst k
    simp only [ite_true]
    exact Znth_replace_Znth_Same 0 _ j _ (by simpa only [Zlength_replace_Znth] using hj)
  · rw [if_neg hkj, Znth_replace_Znth_Diff 0 (replace_Znth a (Znth j xs 0) xs) j k (Znth a xs 0)
      (by simpa only [Zlength_replace_Znth] using hj)
      (by simpa only [Zlength_replace_Znth] using hk) (Ne.symm hkj)]
    by_cases hka : k = a
    · subst k; simp only [ite_true]; exact Znth_replace_Znth_Same 0 xs a _ ha
    · rw [if_neg hka]; exact Znth_replace_Znth_Diff 0 xs a k _ ha hk (Ne.symm hka)


open AUXLib SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_swap_index.quicksort_lib in
theorem loop_swap_preserves__partition_transition (xs : List Int) (low a j high pivot : Int)
    (hlo : 0 ≤ low) (ha : low ≤ a) (haj : a ≤ j) (hjh : j < high)
    (hhigh : high < Zlength xs) (hpx : Znth high xs 0 = pivot)
    (hl : Forall (fun x => x ≤ pivot) (sublist low a xs))
    (hr : Forall (fun x => pivot < x) (sublist a j xs))
    (hv : Znth j xs 0 ≤ pivot) :
    let ys := replace_Znth j (Znth a xs 0) (replace_Znth a (Znth j xs 0) xs)
    Forall (fun x => x ≤ pivot) (sublist low (a + 1) ys) ∧
    Forall (fun x => pivot < x) (sublist (a + 1) (j + 1) ys) ∧
    Znth high ys 0 = pivot := by
  dsimp only
  have hrw := read_swap__partition_transition xs a j
    (ha := by omega) (hj := by omega)
  refine ⟨?_, ?_, ?_⟩
  · apply lomuto_Forall_sublist_by_Znth _ _ low (a + 1) (by omega)
      (by simp only [Zlength_replace_Znth]; omega)
    intro k hk
    rw [hrw k (by omega)]
    by_cases hkj : k = j
    · have hja : a = j := by omega
      simp only [hkj, ite_true]
      simpa only [hja] using hv
    · rw [if_neg hkj]
      by_cases hka : k = a
      · simp only [hka, ite_true]; exact hv
      · rw [if_neg hka]
        exact sublist_at__partition_transition _ xs low a k hlo (by omega) (by omega) hl
  · apply lomuto_Forall_sublist_by_Znth _ _ (a + 1) (j + 1) (by omega)
      (by simp only [Zlength_replace_Znth]; omega)
    intro k hk
    rw [hrw k (by omega)]
    by_cases hkj : k = j
    · simp only [hkj, ite_true]
      exact sublist_at__partition_transition _ xs a j a (by omega) (by omega) (by omega) hr
    · rw [if_neg hkj, if_neg (by omega)]
      exact sublist_at__partition_transition _ xs a j k (by omega) (by omega) (by omega) hr
  · rw [hrw high (by omega), if_neg (by omega), if_neg (by omega)]
    exact hpx


open AUXLib in
theorem extend_sublist__partition_transition (P : Int → Prop) (xs : List Int) (a j : Int)
    (ha : 0 ≤ a) (haj : a ≤ j) (hp : Forall P (sublist a j xs))
    (hj : P (Znth j xs 0)) : Forall P (sublist a (j + 1) xs) := by
  by_cases hb : j < Zlength xs
  · rw [sublist_split a (j + 1) j xs (by omega) (by omega), sublist_single 0 j xs (by omega)]
    apply Forall.iff_forall_mem.mpr
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hp.mem hx
    · have he := List.mem_singleton.mp hx
      simpa only [he] using hj
  · have ht : xs.take j.toNat = xs := List.take_of_length_le (by simp only [Zlength, Int.ofNat_eq_coe] at hb; omega)
    have ht' : xs.take (j + 1).toNat = xs := List.take_of_length_le (by simp only [Zlength, Int.ofNat_eq_coe] at hb; omega)
    simpa only [sublist, ht, ht'] using hp

open AUXLib in
open SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_swap_index.quicksort_lib in
theorem combine_both__recursive_combine (old mid newer : List Int) (left right p : Int)
    (hl : 0 ≤ left) (hr : right < Zlength newer)
    (hp : Permutation old mid) (hq : Permutation mid newer)
    (ho : same_outside_range old mid left (p-1))
    (hn : same_outside_range mid newer (p+1) right)
    (part : partitioned_at old left right p)
    (sl : range_nondecreasing mid left (p-1))
    (sr : range_nondecreasing newer (p+1) right) :
    range_nondecreasing newer left right := by
  have hlen := ho.1
  have hlen' := hn.1
  have hm := partitioned_at_preserved_by_left_local old mid left right p hp hl ho (by omega) part
  have hm' := partitioned_at_preserved_by_right_local mid newer left right p hq hl hn (by omega) hm
  apply quicksort_partition_combine_both_sides_local newer left right p hl hr part.1 hm' _ sr
  apply range_nondecreasing_ext_local mid newer left (p-1) hn.1 _ sl
  intro k hk
  exact hn.2 k (by have := part.1; omega) (Or.inl (by omega))


open AUXLib in
open SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_swap_index.quicksort_lib in
theorem combine_right__recursive_combine (old newer : List Int) (left right p : Int)
    (hl : 0 ≤ left) (hr : right < Zlength newer) (he : p = left)
    (hp : Permutation old newer) (ho : same_outside_range old newer (p+1) right)
    (part : partitioned_at old left right p)
    (sr : range_nondecreasing newer (p+1) right) :
    range_nondecreasing newer left right := by
  have hlen := ho.1
  have hm := partitioned_at_preserved_by_right_local old newer left right p hp hl ho (by omega) part
  exact quicksort_partition_combine_right_only_local newer left right p hl hr he hm sr


open AUXLib in
open SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_swap_index.quicksort_lib in
theorem left_endpoint_combine__recursive_combine (old newer : List Int) (left right : Int)
    (hl : 0 ≤ left) (hlt : left < right) (hp : Permutation old newer)
    (ho : same_outside_range old newer left (right-1))
    (part : partitioned_at old left right right)
    (hs : range_nondecreasing newer left (right-1)) :
    range_nondecreasing newer left right := by
  have hlen := ho.1
  by_cases hr : right < Zlength old
  · have part' := partitioned_at_preserved_by_left_local old newer left right right hp hl ho hr part
    exact quicksort_partition_combine_left_only_local newer left right right hl (by omega) rfl part' hs
  have out : ∀ (l : List Int) (k : Int), Zlength l ≤ k → Znth k l 0 = 0 := by
    intro l k hk
    have hn : l.length ≤ k.toNat := by simp only [Zlength, Int.ofNat_eq_coe] at hk; omega
    simp only [Znth, List.getD_eq_getElem?_getD, List.getElem?_eq_none hn, Option.getD_none]
  have piv : Znth right old 0 = 0 := out old right (by omega)
  have piv' : Znth right newer 0 = 0 := out newer right (by omega)
  intro i j hi hij hj
  by_cases hje : j < right
  · exact hs i j hi hij (by omega)
  have je : j = right := by omega
  subst j
  rw [piv']
  by_cases hiout : Zlength newer ≤ i
  · rw [out newer i hiout]
  have hin : i < Zlength old := by omega
  have clipped : same_outside_range old newer left (Zlength old-1) := by
    refine ⟨hlen, ?_⟩
    intro k hk hkout
    apply ho.2 k hk
    exact Or.inl (by omega)
  have hm := middle_permutation_of_same_outside old newer left (Zlength old-1) hp clipped (by omega) (by omega)
  simp only [Int.sub_add_cancel] at hm
  have eqclip : sublist left right old = sublist left (Zlength old) old := by
    have hn : old.length ≤ right.toNat := by simp only [Zlength, Int.ofNat_eq_coe] at hr; omega
    simp only [sublist, Zlength, Int.ofNat_eq_coe, Int.toNat_natCast, List.take_length, List.take_of_length_le hn]
  have hb : Forall (fun x => x ≤ 0) (sublist left (Zlength old) newer) := by
    apply Forall_permutation _ _ _ hm
    simpa only [← eqclip, piv] using part.2.1
  have hli : 0 ≤ i-left ∧ i-left < Zlength (sublist left (Zlength old) newer) := by
    have hh : Zlength (sublist left (Zlength old) newer) = Zlength old-left :=
      ListLib.Zlength_sublist left (Zlength old) newer (by omega) (by change Zlength old ≤ Zlength newer; omega)
    omega
  have hi' := lomuto_Forall_Znth (fun x => x ≤ 0) _ (i-left) 0 hb hli
  rw [Znth_sublist 0 left (i-left) (Zlength old) newer hl (by omega)] at hi'
  simpa only [Int.sub_add_cancel] using hi'

open AUXLib in
open SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_swap_index.quicksort_lib in
theorem full_range_increasing__public_result (l : List Int)
    (h : range_nondecreasing l 0 (Zlength l - 1)) : AUXLib.Sorting.increasing l := by
  have hs := SimpleC.EE.LLM_bench.Algorithms.selection_sort.selection_sort_lib.increasing_sublist_intro
    l 0 (Zlength l) (by constructor; omega; simp [Zlength]) (Int.le_refl _)
    (by intro i j hij; exact h i j hij.1 hij.2.1 (by omega))
  simpa only [sublist_self l (Zlength l) rfl] using hs
