import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
import ListLib.Base.Positional
import ListLib.General.Length

namespace SimpleC.EE.LLM_bench.Algorithms.subarray_sum_less_than_k
namespace subarray_sum_less_than_k_lib
open AUXLib
set_option linter.unusedVariables false

/-- Nonempty prefix sums, in prefix-length order, as in the Rocq specification. -/
def prefix_sums : List Int → List Int
  | [] => []
  | x :: xs => x :: (prefix_sums xs).map (x + ·)

def subarray_sum_count : List Int → Int → Int
  | [], _ => 0
  | x :: xs, k => Zlength ((prefix_sums (x :: xs)).filter (· < k)) + subarray_sum_count xs k

def window_sum (xs : List Int) (lo hi : Int) : Int := sum (sublist lo hi xs)
def SSKBounds (xs : List Int) : Prop := ∀ i, 0 ≤ i ∧ i < Zlength xs → 1 ≤ Znth i xs 0 ∧ Znth i xs 0 ≤ 1000
def SSKWindow (xs : List Int) (k lo hi total : Int) : Prop :=
  total = window_sum xs lo hi ∧ ∀ i, 0 ≤ i ∧ i < lo → k ≤ window_sum xs i hi

def suffix_count : List Int → Int → Int
  | [], _ => 0
  | x :: xs, k => (if sum (x :: xs) < k then 1 else 0) + suffix_count xs k

theorem prefix_sums_snoc (xs : List Int) (x : Int) :
    prefix_sums (xs ++ [x]) = prefix_sums xs ++ [sum xs + x] := by
  induction xs with
  | nil => simp only [List.nil_append, prefix_sums, List.map_nil, sum, List.foldr_nil, List.foldr_cons, Int.zero_add]
  | cons a xs ih =>
    simp only [List.cons_append, prefix_sums, ih, List.map_append, List.map_cons, List.map_nil, sum, List.foldr_nil, List.foldr_cons]
    congr 2
    congr 1
    omega

private theorem sum_nil : sum [] = 0 := rfl
private theorem sum_cons (a : Int) (xs : List Int) : sum (a :: xs) = a + sum xs := rfl
private theorem sublist_length_Z (lo hi : Int) (xs : List Int)
    (hl : 0 ≤ lo ∧ lo ≤ hi) (hh : hi ≤ Zlength xs) :
    Zlength (sublist lo hi xs) = hi-lo := ListLib.Zlength_sublist lo hi xs hl hh

theorem count_snoc (xs : List Int) (x k : Int) :
    subarray_sum_count (xs ++ [x]) k = subarray_sum_count xs k + suffix_count (xs ++ [x]) k := by
  induction xs with
  | nil =>
    simp only [List.nil_append, subarray_sum_count, prefix_sums, List.map_nil, suffix_count, sum_cons, sum_nil, Int.add_zero]
    split <;> simp_all only [List.filter_cons, List.filter_nil, decide_true, decide_false, Bool.true_eq, Bool.false_eq_true, ↓reduceIte, Zlength_cons, Zlength_nil, Int.add_zero, Int.zero_add]
  | cons a xs ih =>
    change Zlength ((prefix_sums ((a :: xs) ++ [x])).filter (· < k)) + subarray_sum_count (xs ++ [x]) k = _
    rw [prefix_sums_snoc, List.filter_append, Zlength_app, ih]
    simp only [List.cons_append, subarray_sum_count, suffix_count, sum_cons, sum_app, sum_nil, Int.add_zero]
    rw [←Int.add_assoc a (sum xs) x]
    split <;> simp_all only [List.filter_cons, List.filter_nil, decide_true, decide_false, Bool.true_eq, Bool.false_eq_true, ↓reduceIte, Zlength_cons, Zlength_nil] <;> omega

theorem window_empty (xs : List Int) (i : Int) : window_sum xs i i = 0 := by
  unfold window_sum
  rw [Zsublist_nil xs i i (by omega)]
  rfl

theorem window_split (xs : List Int) (lo mid hi : Int)
    (hl : 0 ≤ lo ∧ lo ≤ mid) (hh : mid ≤ hi ∧ hi ≤ Zlength xs) :
    window_sum xs lo hi = window_sum xs lo mid + window_sum xs mid hi := by
  unfold window_sum
  rw [sublist_split lo hi mid xs hl hh, sum_app]

theorem window_extend (xs : List Int) (lo hi : Int)
    (hl : 0 ≤ lo ∧ lo ≤ hi) (hh : hi < Zlength xs) :
    window_sum xs lo (hi+1) = window_sum xs lo hi + Znth hi xs 0 := by
  rw [window_split xs lo hi (hi+1) hl ⟨by omega, by omega⟩]
  unfold window_sum
  rw [sublist_single 0 hi xs ⟨by omega, hh⟩]
  simp only [sum, List.foldr_cons, List.foldr_nil, Int.add_zero]

theorem window_shrink (xs : List Int) (lo hi : Int)
    (hl : 0 ≤ lo ∧ lo < hi) (hh : hi ≤ Zlength xs) :
    window_sum xs (lo+1) hi = window_sum xs lo hi - Znth lo xs 0 := by
  have he := window_split xs lo (lo+1) hi ⟨hl.1, by omega⟩ ⟨by omega, hh⟩
  have hs : window_sum xs lo (lo+1) = Znth lo xs 0 := by
    unfold window_sum
    rw [sublist_single 0 lo xs ⟨hl.1, by omega⟩]
    simp only [sum, List.foldr_cons, List.foldr_nil, Int.add_zero]
  rw [hs] at he
  omega

theorem sum_nonneg (xs : List Int) (h : Forall (fun x => 0 ≤ x) xs) : 0 ≤ sum xs := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons a xs ih =>
    change 0 ≤ a + sum xs
    cases h with
    | cons ha ht =>
      have hs := ih ht
      omega

theorem window_nonneg (xs : List Int) (lo hi : Int) (hb : SSKBounds xs)
    (hl : 0 ≤ lo ∧ lo ≤ hi) (hh : hi ≤ Zlength xs) : 0 ≤ window_sum xs lo hi := by
  apply sum_nonneg
  apply (Forall_Znth (fun x : Int => 0 ≤ x) 0 _).mpr
  intro i hi'
  rw [sublist_length_Z lo hi xs hl hh] at hi'
  rw [Znth_sublist 0 lo i hi xs hl.1 hi']
  have h := hb (i+lo) ⟨by omega, by omega⟩
  omega

theorem window_mono_end (xs : List Int) (i lo hi : Int) (hb : SSKBounds xs)
    (hl : 0 ≤ i ∧ i ≤ lo) (hh : lo ≤ hi ∧ hi ≤ Zlength xs) :
    window_sum xs i lo ≤ window_sum xs i hi := by
  rw [window_split xs i lo hi hl hh]
  have h := window_nonneg xs lo hi hb ⟨by omega, hh.1⟩ hh.2
  omega

theorem window_mono_start (xs : List Int) (i lo hi : Int) (hb : SSKBounds xs)
    (hl : 0 ≤ lo ∧ lo ≤ i) (hh : i ≤ hi ∧ hi ≤ Zlength xs) :
    window_sum xs i hi ≤ window_sum xs lo hi := by
  rw [window_split xs lo i hi hl hh]
  have h := window_nonneg xs lo i hb hl (by omega)
  omega

theorem window_prefix (xs : List Int) (lo hi : Int)
    (hl : 0 ≤ lo ∧ lo ≤ hi) (hh : hi ≤ Zlength xs) :
    window_sum (sublist 0 hi xs) lo hi = window_sum xs lo hi := by
  unfold window_sum
  exact congrArg sum (ListLib.Zsublist_Zsublist0 hi hi lo xs hl.1 ⟨hl.2, le_refl hi⟩)

theorem prefix_extend (xs : List Int) (hi : Int) (h : 0 ≤ hi ∧ hi < Zlength xs) :
    sublist 0 (hi+1) xs = sublist 0 hi xs ++ [Znth hi xs 0] := by
  rw [sublist_split 0 (hi+1) hi xs ⟨by omega, h.1⟩ ⟨by omega, by omega⟩,
    sublist_single 0 hi xs h]

theorem suffix_count_cut (xs : List Int) (k lo : Int)
    (hl : 0 ≤ lo ∧ lo ≤ Zlength xs)
    (hbad : ∀ i, 0 ≤ i ∧ i < lo → k ≤ window_sum xs i (Zlength xs))
    (hgood : ∀ i, lo ≤ i ∧ i < Zlength xs → window_sum xs i (Zlength xs) < k) :
    suffix_count xs k = Zlength xs - lo := by
  induction xs generalizing lo with
  | nil => simp only [Zlength_nil, suffix_count] at *; omega
  | cons a xs ih =>
    have hlen := Zlength_nonneg xs
    have hhead : window_sum (a :: xs) 0 (Zlength xs + 1) = sum (a :: xs) := by
      unfold window_sum
      rw [←Zlength_cons a xs, sublist_self]
      rfl
    have hshift (i : Int) (hi : 0 ≤ i ∧ i ≤ Zlength xs) :
        window_sum (a :: xs) (i+1) (Zlength xs+1) = window_sum xs i (Zlength xs) := by
      unfold window_sum
      rw [sublist_cons2 (i+1) (Zlength xs+1) a xs ⟨by omega, by omega⟩ (by rw [Zlength_cons])]
      simp only [Int.add_sub_cancel]
    simp only [Zlength_cons] at hl hbad hgood ⊢
    by_cases hz : lo = 0
    · subst lo
      have ht : sum (a :: xs) < k := by rw [←hhead]; exact hgood 0 ⟨by omega, by omega⟩
      rw [suffix_count, if_pos ht, ih 0 ⟨by omega, hlen⟩]
      · omega
      · intro i hi; omega
      · intro i hi
        rw [←hshift i ⟨hi.1, by omega⟩]
        exact hgood (i+1) ⟨by omega, by omega⟩
    · have ht : ¬sum (a :: xs) < k := by
        have h := hbad 0 ⟨by omega, by omega⟩
        rw [hhead] at h
        omega
      rw [suffix_count, if_neg ht, ih (lo-1) ⟨by omega, by omega⟩]
      · omega
      · intro i hi
        rw [←hshift i ⟨hi.1, by omega⟩]
        exact hbad (i+1) ⟨by omega, by omega⟩
      · intro i hi
        rw [←hshift i ⟨by omega, by omega⟩]
        exact hgood (i+1) ⟨by omega, by omega⟩

theorem window_count_step (xs : List Int) (k lo hi total : Int)
    (hb : SSKBounds xs) (hl : 0 ≤ lo ∧ lo ≤ hi) (hh : hi ≤ Zlength xs)
    (hw : SSKWindow xs k lo hi total) (ht : total < k) :
    suffix_count (sublist 0 hi xs) k = hi-lo := by
  have hlen : Zlength (sublist 0 hi xs) = hi := ListLib.Zlength_sublist0 hi xs ⟨by omega, hh⟩
  suffices hc : suffix_count (sublist 0 hi xs) k = Zlength (sublist 0 hi xs) - lo by
    simpa only [hlen] using hc
  apply suffix_count_cut
  · omega
  · intro i hi'
    rw [hlen, window_prefix xs i hi ⟨hi'.1, by omega⟩ hh]
    exact hw.2 i hi'
  · intro i hi'
    rw [hlen, window_prefix xs i hi ⟨by omega, by omega⟩ hh]
    have hm := window_mono_start xs i lo hi hb ⟨hl.1, hi'.1⟩ ⟨by omega, hh⟩
    have he := hw.1
    omega

theorem window_init (xs : List Int) (k : Int) : SSKWindow xs k 0 0 0 := by
  exact ⟨(window_empty xs 0).symm, fun i hi => by omega⟩

theorem window_push (xs : List Int) (k lo hi total : Int) (hb : SSKBounds xs)
    (hl : 0 ≤ lo ∧ lo ≤ hi) (hh : hi < Zlength xs) (hw : SSKWindow xs k lo hi total) :
    SSKWindow xs k lo (hi+1) (total+Znth hi xs 0) := by
  constructor
  · rw [window_extend xs lo hi hl hh, hw.1]
  · intro i hi'
    have h := hw.2 i hi'
    have hm := window_mono_end xs i hi (hi+1) hb ⟨hi'.1, by omega⟩ ⟨by omega, by omega⟩
    omega

theorem window_pop (xs : List Int) (k lo hi total : Int)
    (hl : 0 ≤ lo ∧ lo < hi) (hh : hi ≤ Zlength xs)
    (hw : SSKWindow xs k lo hi total) (ht : k ≤ total) :
    SSKWindow xs k (lo+1) hi (total-Znth lo xs 0) := by
  constructor
  · rw [window_shrink xs lo hi hl hh, hw.1]
  · intro i hi'
    by_cases he : i = lo
    · subst i; exact hw.1 ▸ ht
    · exact hw.2 i ⟨hi'.1, by omega⟩

theorem window_count_increment (xs : List Int) (k lo right total : Int)
    (hb : SSKBounds xs) (hr : 0 ≤ right ∧ right < Zlength xs) (hl : 0 ≤ lo ∧ lo ≤ right+1)
    (hw : SSKWindow xs k lo (right+1) total) (ht : total < k) :
    subarray_sum_count (sublist 0 (right+1) xs) k =
      subarray_sum_count (sublist 0 right xs) k + (right-lo+1) := by
  rw [prefix_extend xs right hr, count_snoc, ←prefix_extend xs right hr,
    window_count_step xs k lo (right+1) total hb hl (by omega) hw ht]
  omega

theorem prefix_sums_positive (xs : List Int) (h : Forall (fun x => 1 ≤ x) xs) :
    Forall (fun s => 1 ≤ s) (prefix_sums xs) := by
  induction h with
  | nil => exact .nil
  | @cons x xs hx ht ih =>
    apply Forall.cons hx
    have map_pos : ∀ (ys : List Int), Forall (fun s => 1 ≤ s) ys →
        Forall (fun s => 1 ≤ s) (ys.map (x + ·)) := by
      intro ys hy
      induction hy with
      | nil => exact .nil
      | cons ha ht ih => exact .cons (by dsimp only; omega) ih
    exact map_pos _ ih

theorem filter_small_empty (xs : List Int) (k : Int)
    (h : Forall (fun s => 1 ≤ s) xs) (hk : k ≤ 1) : xs.filter (· < k) = [] := by
  induction h with
  | nil => rfl
  | @cons x xs hx ht ih =>
    have hn : ¬x < k := by omega
    simp only [List.filter_cons, hn, decide_false, Bool.false_eq_true, ↓reduceIte, ih]

theorem count_small_k (xs : List Int) (k : Int)
    (h : Forall (fun x => 1 ≤ x) xs) (hk : k ≤ 1) : subarray_sum_count xs k = 0 := by
  induction h with
  | nil => rfl
  | @cons x xs hx ht ih =>
    rw [subarray_sum_count, filter_small_empty _ k (prefix_sums_positive _ (.cons hx ht)) hk, Zlength_nil, ih]
    rfl


end subarray_sum_less_than_k_lib
export subarray_sum_less_than_k_lib (subarray_sum_count SSKBounds SSKWindow)
end SimpleC.EE.LLM_bench.Algorithms.subarray_sum_less_than_k
