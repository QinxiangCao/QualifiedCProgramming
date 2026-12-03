import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_table

namespace CF00P082
open AUXLib

theorem read_update {n k i j r c v : Int} {xs : List Int}
    (hlen : Zlength xs = (n+1)*(k+1)) (hi : 0 ≤ i ∧ i ≤ n) (hj : 0 ≤ j ∧ j ≤ k)
    (hr : 0 ≤ r ∧ r ≤ n) (hc : 0 ≤ c ∧ c ≤ k) (hne : i ≠ r ∨ j ≠ c) :
    Znth (P082Index k r c) (replace_Znth (P082Index k i j) v xs) 0 =
      Znth (P082Index k r c) xs 0 := by
  apply Znth_replace_Znth_Diff 0 xs
  · rw [hlen]; exact index_bounds hi hj
  · rw [hlen]; exact index_bounds hr hc
  · intro he
    have hh := index_injective hj hc he
    rcases hne with h | h
    · exact h hh.1
    · exact h hh.2

theorem raw_update {n k i j r c vd vp : Int} {dp pref : List Int}
    (hd : Zlength dp = (n+1)*(k+1)) (hp : Zlength pref = (n+1)*(k+1))
    (hi : 1 ≤ i ∧ i ≤ n) (hj : 2 ≤ j ∧ j ≤ k)
    (hr : 1 ≤ r ∧ r ≤ n) (hc : 2 ≤ c ∧ c ≤ j) (horder : c < j ∨ r ≤ i) :
    P082RawCell k r c (replace_Znth (P082Index k i j) vd dp)
      (replace_Znth (P082Index k i j) vp pref) = P082RawCell k r c dp pref := by
  have h1 := read_update (v:=vp) hp (by omega : 0 ≤ i ∧ i ≤ n) (by omega : 0 ≤ j ∧ j ≤ k)
    (show 0 ≤ r-1 ∧ r-1 ≤ n by omega) (show 0 ≤ c-1 ∧ c-1 ≤ k by omega)
    (Or.inr (by omega : j ≠ c-1))
  have h2 (h : 3 ≤ r) := read_update (v:=vd) hd (by omega : 0 ≤ i ∧ i ≤ n) (by omega : 0 ≤ j ∧ j ≤ k)
    (show 0 ≤ r-2 ∧ r-2 ≤ n by omega) (show 0 ≤ c-1 ∧ c-1 ≤ k by omega)
    (Or.inr (by omega : j ≠ c-1))
  have h3 (h : c = k) := read_update (v:=vp) hp (by omega : 0 ≤ i ∧ i ≤ n) (by omega : 0 ≤ j ∧ j ≤ k)
    (show 0 ≤ r-1 ∧ r-1 ≤ n by omega) (show 0 ≤ k ∧ k ≤ k by omega)
    (Or.inl (by omega : i ≠ r-1))
  have h4 (h : c = k) (h' : 3 ≤ r) := read_update (v:=vd) hd (by omega : 0 ≤ i ∧ i ≤ n) (by omega : 0 ≤ j ∧ j ≤ k)
    (show 0 ≤ r-2 ∧ r-2 ≤ n by omega) (show 0 ≤ k ∧ k ≤ k by omega)
    (Or.inl (by omega : i ≠ r-2))
  unfold P082RawCell
  rw [h1]
  by_cases hrow : 3 ≤ r
  · simp only [if_pos hrow]
    rw [h2 hrow]
    by_cases hcol : c = k
    · simp only [if_pos hcol]; rw [h3 hcol, h4 hcol hrow]
    · simp only [if_neg hcol]
  · simp only [if_neg hrow]
    by_cases hcol : c = k
    · simp only [if_pos hcol]; rw [h3 hcol]
    · simp only [if_neg hcol]

theorem base_update {n k i j vd vp : Int} {dp pref : List Int}
    (hi : 1 ≤ i ∧ i ≤ n) (hj : 2 ≤ j ∧ j ≤ k)
    (hvd : 0 ≤ vd ∧ vd < P082Modulus) (hvp : 0 ≤ vp ∧ vp < P082Modulus)
    (h : P082BaseColumns n k dp pref) :
    P082BaseColumns n k (replace_Znth (P082Index k i j) vd dp)
      (replace_Znth (P082Index k i j) vp pref) := by
  have hidx := index_bounds (show 0 ≤ i ∧ i ≤ n by omega) (show 0 ≤ j ∧ j ≤ k by omega)
  have hid : 0 ≤ P082Index k i j ∧ P082Index k i j < Zlength dp := by rw [h.1]; exact hidx
  have hip : 0 ≤ P082Index k i j ∧ P082Index k i j < Zlength pref := by rw [h.2.1]; exact hidx
  refine ⟨by rw [Zlength_replace_Znth, h.1], by rw [Zlength_replace_Znth, h.2.1], ?_, ?_, ?_⟩
  · intro q hq
    rw [Zlength_replace_Znth] at hq
    by_cases he : P082Index k i j = q
    · subst q
      rw [Znth_replace_Znth_Same 0 dp _ _ hid, Znth_replace_Znth_Same 0 pref _ _ hip]
      exact ⟨hvd, hvp⟩
    · rw [Znth_replace_Znth_Diff 0 dp _ _ _ hid hq he,
        Znth_replace_Znth_Diff 0 pref _ _ _ hip (by rw [h.2.1, ←h.1]; exact hq) he]
      exact h.2.2.1 q hq
  · intro row hr
    rw [read_update h.1 (by omega) (by omega) (by omega : 0 ≤ row ∧ row ≤ n) (by omega) (Or.inr (by omega : j ≠ 1)),
      read_update h.2.1 (by omega) (by omega) (by omega : 0 ≤ row ∧ row ≤ n) (by omega) (Or.inr (by omega : j ≠ 1))]
    exact h.2.2.2.1 row hr
  · intro col hc
    rw [read_update h.1 (by omega) (by omega) (by omega : 0 ≤ (0 : Int) ∧ 0 ≤ n) hc (Or.inl (by omega : i ≠ 0)),
      read_update h.2.1 (by omega) (by omega) (by omega : 0 ≤ (0 : Int) ∧ 0 ≤ n) hc (Or.inl (by omega : i ≠ 0))]
    exact h.2.2.2.2 col hc

theorem cell_earlier {n k i j r c vd vp : Int} {dp pref : List Int}
    (hd : Zlength dp = (n+1)*(k+1)) (hp : Zlength pref = (n+1)*(k+1))
    (hi : 1 ≤ i ∧ i ≤ n) (hj : 2 ≤ j ∧ j ≤ k)
    (hr : 1 ≤ r ∧ r ≤ n) (hc : 2 ≤ c ∧ c ≤ j) (horder : c < j ∨ r < i)
    (hcell : P082CellEquation k r c dp pref) :
    P082CellEquation k r c (replace_Znth (P082Index k i j) vd dp)
      (replace_Znth (P082Index k i j) vp pref) := by
  have hne : i ≠ r ∨ j ≠ c := by omega
  have hprev : i ≠ r-1 ∨ j ≠ c := by omega
  unfold P082CellEquation
  rw [read_update hd (by omega) (by omega) (by omega) (by omega) hne,
    read_update hp (by omega) (by omega) (by omega) (by omega) hne,
    raw_update hd hp hi hj hr hc (by omega),
    read_update hp (by omega) (by omega) (by omega : 0 ≤ r-1 ∧ r-1 ≤ n) (by omega) hprev]
  exact hcell

theorem column_step {n k i j : Int} {dp pref : List Int}
    (hi : 1 ≤ i ∧ i ≤ n) (hj : 2 ≤ j ∧ j ≤ k)
    (h : P082ColumnProgress n k j i dp pref) :
    P082ColumnProgress n k j (i+1)
      (replace_Znth (P082Index k i j) (P082Norm (P082RawCell k i j dp pref)) dp)
      (replace_Znth (P082Index k i j)
        (P082Norm (Znth (P082Index k (i-1) j) pref 0 + P082Norm (P082RawCell k i j dp pref))) pref) := by
  have hd := h.1.1.1
  have hp := h.1.1.2.1
  refine ⟨⟨base_update hi hj (norm_bounds _) (norm_bounds _) h.1.1, ?_⟩, ?_⟩
  · intro c r hc hr
    exact cell_earlier hd hp hi hj hr (by omega) (Or.inl hc.2) (h.1.2 c r hc hr)
  · intro r hr
    by_cases he : r = i
    · subst r
      have hidx := index_bounds (show 0 ≤ i ∧ i ≤ n by omega) (show 0 ≤ j ∧ j ≤ k by omega)
      have hid : 0 ≤ P082Index k i j ∧ P082Index k i j < Zlength dp := by rw [hd]; exact hidx
      have hip : 0 ≤ P082Index k i j ∧ P082Index k i j < Zlength pref := by rw [hp]; exact hidx
      unfold P082CellEquation
      rw [Znth_replace_Znth_Same 0 dp _ _ hid, Znth_replace_Znth_Same 0 pref _ _ hip,
        raw_update hd hp hi hj hi (by omega) (Or.inr (le_refl i)),
        read_update hp (by omega) (by omega) (by omega : 0 ≤ i-1 ∧ i-1 ≤ n) (by omega)
          (Or.inl (by omega : i ≠ i-1))]
      exact ⟨rfl, rfl⟩
    · exact cell_earlier hd hp hi hj (by omega) (by omega) (Or.inr (by omega)) (h.2 r (by omega))

theorem semantic_cell_earlier {n k i j r c vd vp : Int} {dp pref : List Int}
    (hd : Zlength dp = (n+1)*(k+1)) (hp : Zlength pref = (n+1)*(k+1))
    (hi : 1 ≤ i ∧ i ≤ n) (hj : 2 ≤ j ∧ j ≤ k)
    (hr : 0 ≤ r ∧ r ≤ n) (hc : 1 ≤ c ∧ c ≤ j) (horder : c < j ∨ r < i)
    (hcell : P082SemanticCell k r c dp pref) :
    P082SemanticCell k r c (replace_Znth (P082Index k i j) vd dp)
      (replace_Znth (P082Index k i j) vp pref) := by
  have hne : i ≠ r ∨ j ≠ c := by omega
  unfold P082SemanticCell
  rw [read_update hd (by omega) (by omega) hr (by omega) hne,
    read_update hp (by omega) (by omega) hr (by omega) hne]
  exact hcell

theorem semantic_step {n k i j vd vp : Int} {dp pref : List Int}
    (hd : Zlength dp = (n+1)*(k+1)) (hp : Zlength pref = (n+1)*(k+1))
    (hi : 1 ≤ i ∧ i ≤ n) (hj : 2 ≤ j ∧ j ≤ k)
    (hv : vd = P082Norm (if j < k then P082ExactCoreCount i j else P082SaturatedCoreCount i k) ∧
      vp = P082Norm (P082PrefixCoreCount i j k))
    (h : P082SemanticProgress n k j i dp pref) :
    P082SemanticProgress n k j (i+1) (replace_Znth (P082Index k i j) vd dp)
      (replace_Znth (P082Index k i j) vp pref) := by
  refine ⟨?_, ?_⟩
  · intro c r hc hr
    exact semantic_cell_earlier hd hp hi hj hr (by omega) (Or.inl hc.2) (h.1 c r hc hr)
  · intro r hr
    by_cases he : r = i
    · subst r
      have hidx := index_bounds (show 0 ≤ i ∧ i ≤ n by omega) (show 0 ≤ j ∧ j ≤ k by omega)
      have hid : 0 ≤ P082Index k i j ∧ P082Index k i j < Zlength dp := by rw [hd]; exact hidx
      have hip : 0 ≤ P082Index k i j ∧ P082Index k i j < Zlength pref := by rw [hp]; exact hidx
      unfold P082SemanticCell
      rw [Znth_replace_Znth_Same 0 dp _ _ hid, Znth_replace_Znth_Same 0 pref _ _ hip]
      exact hv
    · exact semantic_cell_earlier hd hp hi hj (by omega) (by omega) (Or.inr (by omega)) (h.2 r (by omega))

end CF00P082
