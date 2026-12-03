import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_table

namespace CF00P082
open AUXLib

theorem init_zero {n k len : Int} (hn : 0 ≤ n) (hk : 0 ≤ k)
    (hlen : len = (n+1)*(k+1)) :
    P082InitState n k 1 (List.replicate len.toNat 0) (List.replicate len.toNat 0) := by
  have hnonneg : 0 ≤ len := by rw [hlen]; positivity
  have hl : Zlength (List.replicate len.toNat (0 : Int)) = (n+1)*(k+1) := by
    change ((List.replicate len.toNat (0 : Int)).length : Int) = _
    rw [List.length_replicate, Int.toNat_of_nonneg hnonneg, hlen]
  refine ⟨hl, hl, ?_, ?_, ?_, ?_⟩
  · intro q _; simp only [Znth_repeat, P082Modulus]; omega
  · intro row hr; omega
  · intro row _; simp only [Znth_repeat, and_self]
  · intro row col _ _ _; simp only [Znth_repeat, and_self]

theorem init_step {n k i : Int} {dp pref : List Int}
    (hk : 2 ≤ k) (hi : 1 ≤ i ∧ i ≤ n) (hn : n < P082Modulus)
    (h : P082InitState n k i dp pref) :
    P082InitState n k (i+1) (replace_Znth (P082Index k i 1) 1 dp)
      (replace_Znth (P082Index k i 1)
        (Z.rem (Znth (P082Index k (i-1) 1) pref 0 + 1) 998244353) pref) := by
  rcases h with ⟨hd, hp, hb, done, todo, hz⟩
  have hidx := index_bounds (k:=k) (row:=i) (col:=1) (show 0 ≤ i ∧ i ≤ n by omega) (by omega)
  have hid : 0 ≤ P082Index k i 1 ∧ P082Index k i 1 < Zlength dp := by rw [hd]; exact hidx
  have hip : 0 ≤ P082Index k i 1 ∧ P082Index k i 1 < Zlength pref := by rw [hp]; exact hidx
  have hprev : Znth (P082Index k (i-1) 1) pref 0 = i-1 := by
    by_cases he : i = 1
    · subst i; simpa only [sub_self] using (hz 0 1 (by omega) (by omega) (Or.inl rfl)).2
    · exact (done (i-1) (by omega)).2
  have hv : Z.rem (Znth (P082Index k (i-1) 1) pref 0 + 1) 998244353 = i := by
    rw [hprev]
    have he : i-1+1 = i := by omega
    rw [he]
    change Int.tmod i 998244353 = i
    rw [Int.tmod_eq_emod_of_nonneg (by omega)]
    exact Int.emod_eq_of_lt (by omega) (by change n < 998244353 at hn; omega)
  rw [hv]
  refine ⟨by rw [Zlength_replace_Znth, hd], by rw [Zlength_replace_Znth, hp], ?_, ?_, ?_, ?_⟩
  · intro q hq
    rw [Zlength_replace_Znth] at hq
    by_cases he : P082Index k i 1 = q
    · subst q
      rw [Znth_replace_Znth_Same 0 dp _ _ hid, Znth_replace_Znth_Same 0 pref _ _ hip]
      unfold P082Modulus at hn ⊢; omega
    · rw [Znth_replace_Znth_Diff 0 dp _ q _ hid hq he,
        Znth_replace_Znth_Diff 0 pref _ q _ hip (by rw [hp, ←hd]; exact hq) he]
      exact hb q hq
  · intro row hr
    by_cases he : row = i
    · subst row
      rw [Znth_replace_Znth_Same 0 dp _ _ hid, Znth_replace_Znth_Same 0 pref _ _ hip]
      exact ⟨rfl, rfl⟩
    · have hrow := index_bounds (k:=k) (row:=row) (col:=1)
        (show 0 ≤ row ∧ row ≤ n by omega) (by omega)
      have hne : P082Index k i 1 ≠ P082Index k row 1 := by
        intro hh; have := (index_injective (by omega) (by omega) hh).1; omega
      rw [Znth_replace_Znth_Diff 0 dp _ _ _ hid (by rw [hd]; exact hrow) hne,
        Znth_replace_Znth_Diff 0 pref _ _ _ hip (by rw [hp]; exact hrow) hne]
      exact done row (by omega)
  · intro row hr
    have hrow := index_bounds (k:=k) (row:=row) (col:=1)
      (show 0 ≤ row ∧ row ≤ n by omega) (by omega)
    have hne : P082Index k i 1 ≠ P082Index k row 1 := by
      intro hh; have := (index_injective (by omega) (by omega) hh).1; omega
    rw [Znth_replace_Znth_Diff 0 dp _ _ _ hid (by rw [hd]; exact hrow) hne,
      Znth_replace_Znth_Diff 0 pref _ _ _ hip (by rw [hp]; exact hrow) hne]
    exact todo row (by omega)
  · intro row col hr hc hshape
    have hrow := index_bounds hr hc
    have hne : P082Index k i 1 ≠ P082Index k row col := by
      intro hh; have := index_injective (by omega) hc hh; rcases hshape with h | h | h <;> omega
    rw [Znth_replace_Znth_Diff 0 dp _ _ _ hid (by rw [hd]; exact hrow) hne,
      Znth_replace_Znth_Diff 0 pref _ _ _ hip (by rw [hp]; exact hrow) hne]
    exact hz row col hr hc hshape

end CF00P082
