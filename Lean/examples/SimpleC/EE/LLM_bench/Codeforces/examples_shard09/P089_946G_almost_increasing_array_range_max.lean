import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_lib

namespace CF09P089
open AUXLib SumLib
noncomputable section
open Classical

theorem fold_max_bounds (xs : List Int) (base : Int) :
    base ≤ xs.foldr max base ∧ ∀ x ∈ xs, x ≤ xs.foldr max base := by
  induction xs with
  | nil => exact ⟨le_refl _, fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons x xs ih =>
    refine ⟨le_trans ih.1 (le_max_right _ _), ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with he | he
    · subst y; exact le_max_left _ _
    · exact le_trans (ih.2 y he) (le_max_right _ _)

theorem fold_max_attained (xs : List Int) (base : Int) :
    xs.foldr max base = base ∨ xs.foldr max base ∈ xs := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    change max x (xs.foldr max base) = base ∨ max x (xs.foldr max base) ∈ x::xs
    by_cases h : x ≤ xs.foldr max base
    · rw [max_eq_right h]
      rcases ih with he | he
      · exact Or.inl he
      · exact Or.inr (List.mem_cons_of_mem _ he)
    · rw [max_eq_left (by omega)]
      exact Or.inr List.mem_cons_self

theorem fold_max_le {xs : List Int} {base upper : Int} (hb : base ≤ upper)
    (h : ∀ x ∈ xs, x ≤ upper) : xs.foldr max base ≤ upper := by
  induction xs with
  | nil => exact hb
  | cons x xs ih =>
    exact max_le (h x List.mem_cons_self) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem fold_max_append (xs ys : List Int) (base : Int) :
    (xs++ys).foldr max base = max (xs.foldr max base) (ys.foldr max base) := by
  induction xs with
  | nil =>
    simp only [List.nil_append, List.foldr_nil]
    exact (max_eq_right (fold_max_bounds ys base).1).symm
  | cons x xs ih =>
    simp only [List.cons_append, List.foldr_cons, ih, max_assoc]

theorem range_concat {lo mid hi : Int} (hl : lo ≤ mid) (hh : mid ≤ hi) :
    Zrange lo hi = Zrange lo mid ++ Zrange mid hi := by
  unfold Zrange
  have hn : (hi-lo).toNat=(mid-lo).toNat+(hi-mid).toNat := by omega
  rw [hn, Zrange_aux_app]
  have he : lo+((mid-lo).toNat : Int)=mid := by omega
  simp only [Int.ofNat_eq_coe, he]

theorem range_max_empty (m : List Int) {lo hi : Int} (hh : hi ≤ lo) : RangeMax m lo hi=MaxBitNeg := by
  unfold RangeMax Zrange
  have he : (hi-lo).toNat=0 := by omega
  rw [he]; rfl

theorem range_max_concat (m : List Int) {lo mid hi : Int} (hl : lo ≤ mid) (hh : mid ≤ hi) :
    RangeMax m lo hi = max (RangeMax m lo mid) (RangeMax m mid hi) := by
  unfold RangeMax
  rw [range_concat hl hh, List.map_append, fold_max_append]

theorem range_max_bounds (m : List Int) (lo hi : Int) : MaxBitNeg ≤ RangeMax m lo hi ∧
    ∀ q, lo ≤ q ∧ q < hi → Znth q m 0 ≤ RangeMax m lo hi := by
  have h := fold_max_bounds ((Zrange lo hi).map (fun q => Znth q m 0)) MaxBitNeg
  refine ⟨h.1, ?_⟩
  intro q hq
  exact h.2 _ (List.mem_map.mpr ⟨q, (In_Zrange lo hi q).mp hq, rfl⟩)

theorem range_max_attained (m : List Int) (lo hi : Int) : RangeMax m lo hi=MaxBitNeg ∨
    ∃ q, (lo ≤ q ∧ q < hi) ∧ RangeMax m lo hi=Znth q m 0 := by
  rcases fold_max_attained ((Zrange lo hi).map (fun q => Znth q m 0)) MaxBitNeg with he | he
  · exact Or.inl he
  · obtain ⟨q, hq, heq⟩ := List.mem_map.mp he
    exact Or.inr ⟨q, (In_Zrange lo hi q).mpr hq, heq.symm⟩

theorem range_max_le {m : List Int} {lo hi upper : Int} (hb : MaxBitNeg ≤ upper)
    (h : ∀ q, lo ≤ q ∧ q < hi → Znth q m 0 ≤ upper) : RangeMax m lo hi ≤ upper := by
  apply fold_max_le hb
  intro x hx
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
  exact h q ((In_Zrange lo hi q).mpr hq)

theorem fold_max_raise (indices : List Int) (f : Int → Int) (target v base : Int) :
    (indices.map (fun q => if q=target then max (f q) v else f q)).foldr max base =
      if target ∈ indices then max ((indices.map f).foldr max base) v else (indices.map f).foldr max base := by
  induction indices with
  | nil => simp only [List.map_nil, List.foldr_nil, List.not_mem_nil, ite_false]
  | cons q qs ih =>
    simp only [List.map_cons, List.foldr_cons, ih, List.mem_cons]
    by_cases he : q=target <;> by_cases ht : target ∈ qs
    · simp only [he, ht, ite_true, true_or]; omega
    · simp only [he, ht, ite_true, ite_false, or_false]; omega
    · have he' : target ≠ q := Ne.symm he
      simp only [he, he', ht, ite_false, ite_true, false_or]; omega
    · have he' : target ≠ q := Ne.symm he
      simp only [he, he', ht, ite_false, false_or]

theorem range_max_insert {m : List Int} {lo hi target v : Int}
    (hl : 0 ≤ lo) (hh : hi ≤ Zlength m) (ht : 0 ≤ target ∧ target < Zlength m) :
    RangeMax (MaxBitInsert m target v) lo hi =
      if lo ≤ target ∧ target < hi then max (RangeMax m lo hi) v else RangeMax m lo hi := by
  have he : (Zrange lo hi).map (fun q => Znth q (MaxBitInsert m target v) 0) =
      (Zrange lo hi).map (fun q => if q=target then max (Znth q m 0) v else Znth q m 0) := by
    apply List.map_congr_left
    intro q hq
    have hqi := (In_Zrange lo hi q).mpr hq
    unfold MaxBitInsert
    by_cases heq : q=target
    · subst q
      rw [Znth_replace_Znth_Same 0 m _ _ ht, if_pos rfl]
    · rw [Znth_replace_Znth_Diff 0 m _ _ _ ht (by omega) (Ne.symm heq), if_neg heq]
  unfold RangeMax
  rw [he, fold_max_raise]
  have hm : target ∈ Zrange lo hi ↔ lo ≤ target ∧ target < hi := (In_Zrange lo hi target).symm
  by_cases hx : target ∈ Zrange lo hi
  · rw [if_pos hx, if_pos (hm.mp hx)]
  · rw [if_neg hx, if_neg (fun h => hx (hm.mpr h))]

end
end CF09P089
