import AUXLib.Arithmetic
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_saturated
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_update

namespace CF00P082
open AUXLib
noncomputable section
open Classical

theorem norm_add (a b : Int) : P082Norm (P082Norm a + P082Norm b) = P082Norm (a+b) := by
  exact (Int.add_emod a b P082Modulus).symm

theorem norm_sub (a b : Int) : P082Norm (P082Norm a - P082Norm b) = P082Norm (a-b) := by
  exact (Int.sub_emod a b P082Modulus).symm

theorem norm_add_congr {a b c d : Int} (ha : P082Norm a = P082Norm c)
    (hb : P082Norm b = P082Norm d) : P082Norm (a+b) = P082Norm (c+d) := by
  rw [←norm_add, ha, hb, norm_add]

theorem prefix_step {row col k : Int} (hr : 1 ≤ row) (hc : col ≤ k) :
    P082PrefixCoreCount row col k = P082PrefixCoreCount (row-1) col k +
      (if col < k then P082ExactCoreCount row col else P082SaturatedCoreCount row k) := by
  unfold P082PrefixCoreCount
  have h := sum_range_succ (lo:=0) (hi:=row-1) (by omega)
    (fun total => if col < k then P082ExactCoreCount total col else P082SaturatedCoreCount total col)
  have he : row-1+1 = row := by omega
  rw [he] at h
  by_cases hlt : col < k
  · simpa only [hlt, ite_true] using h
  · have heq : col = k := by omega
    simpa only [heq] using h

theorem raw_semantic {n k row col : Int} {dp pref : List Int}
    (hr : 1 ≤ row ∧ row ≤ n) (hc : 2 ≤ col ∧ col ≤ k)
    (h : P082SemanticProgress n k col row dp pref) :
    P082Norm (P082RawCell k row col dp pref) =
      P082Norm (if col < k then P082ExactCoreCount row col else P082SaturatedCoreCount row k) := by
  have hprev := h.1 (col-1) (row-1) (by omega) (by omega)
  have hprev2 (hrow : 3 ≤ row) := h.1 (col-1) (row-2) (by omega) (by omega)
  have hlt : col-1 < k := by omega
  have hfirst : P082Norm (Znth (P082Index k (row-1) (col-1)) pref 0 -
      (if 3 ≤ row then Znth (P082Index k (row-2) (col-1)) dp 0 else 0)) =
      P082Norm (P082ExactCoreCount row col) := by
    rw [exact_recurrence_c hc.1 hc.2, hprev.2]
    by_cases hs : 3 ≤ row
    · simp only [hs, ite_true, (hprev2 hs).1, hlt, ite_true]
      exact norm_sub _ _
    · simp only [hs, ite_false, sub_zero, P082Norm, Int.emod_emod]
  unfold P082RawCell
  by_cases he : col = k
  · subst col
    have hsame := h.2 (row-1) (by omega)
    have hsame2 (hrow : 3 ≤ row) := h.2 (row-2) (by omega)
    simp only [ite_true, lt_self_iff_false, ite_false]
    rw [saturated_recurrence_c hc.1]
    apply norm_add_congr
    · simpa only [exact_recurrence_c hc.1 (le_refl k)] using hfirst
    · rw [hsame.2]
      by_cases hs : 3 ≤ row
      · simp only [hs, ite_true, (hsame2 hs).1, lt_self_iff_false, ite_false]
        exact norm_sub _ _
      · simp only [hs, ite_false, sub_zero, P082Norm, Int.emod_emod]
  · have hcol : col < k := by omega
    simpa only [he, hcol, ite_false, ite_true, add_zero] using hfirst

theorem semantic_values {n k row col : Int} {dp pref : List Int}
    (hr : 1 ≤ row ∧ row ≤ n) (hc : 2 ≤ col ∧ col ≤ k)
    (h : P082SemanticProgress n k col row dp pref) :
    P082Norm (P082RawCell k row col dp pref) =
      P082Norm (if col < k then P082ExactCoreCount row col else P082SaturatedCoreCount row k) ∧
    P082Norm (Znth (P082Index k (row-1) col) pref 0 + P082Norm (P082RawCell k row col dp pref)) =
      P082Norm (P082PrefixCoreCount row col k) := by
  have hv := raw_semantic hr hc h
  refine ⟨hv, ?_⟩
  rw [(h.2 (row-1) (by omega)).2, hv, norm_add, prefix_step hr.1 hc.2]

theorem semantic_column_step {n k row col : Int} {dp pref : List Int}
    (hd : Zlength dp = (n+1)*(k+1)) (hp : Zlength pref = (n+1)*(k+1))
    (hr : 1 ≤ row ∧ row ≤ n) (hc : 2 ≤ col ∧ col ≤ k)
    (h : P082SemanticProgress n k col row dp pref) :
    P082SemanticProgress n k col (row+1)
      (replace_Znth (P082Index k row col) (P082Norm (P082RawCell k row col dp pref)) dp)
      (replace_Znth (P082Index k row col)
        (P082Norm (Znth (P082Index k (row-1) col) pref 0 + P082Norm (P082RawCell k row col dp pref))) pref) :=
  semantic_step hd hp hr hc (semantic_values hr hc h) h

theorem semantic_final {n k : Int} {dp pref : List Int} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (h : P082SemanticColumns n k (k+1) dp pref) :
    P082FinalExpression k n dp = P082CanonicalAnswer n k := by
  have h1 := (h k n (by omega) (by omega)).1
  have h2 := (h (k-1) (n-2) (by omega) (by omega)).1
  have h3 := (h k (n-2) (by omega) (by omega)).1
  have hlt : k-1 < k := by omega
  simp only [hlt, lt_self_iff_false, ite_true, ite_false] at h1 h2 h3
  unfold P082FinalExpression P082CanonicalAnswer
  rw [h1, h2, h3]
  simp only [P082Norm, Int.add_emod, Int.emod_emod]

theorem normalized_rem (x : Int) :
    Z.rem (Z.rem x P082Modulus + P082Modulus) P082Modulus = P082Norm x := by
  have hb := rem_bounds x P082Modulus (by decide)
  change -P082Modulus < x.tmod P082Modulus ∧ x.tmod P082Modulus < P082Modulus at hb
  unfold Z.rem
  rw [Int.tmod_eq_emod_of_nonneg (show 0 ≤ x.tmod P082Modulus + P082Modulus by exact le_of_lt (by omega))]
  have he := Int.tmod_add_tdiv_mul x P082Modulus
  have heq : x.tmod P082Modulus + P082Modulus = x + (1-x.tdiv P082Modulus)*P082Modulus := by nlinarith
  rw [heq, Int.add_mul_emod_self_right]
  rfl

end
end CF00P082
