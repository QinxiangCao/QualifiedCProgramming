import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_init
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_count_base

namespace CF00P082
open AUXLib

theorem semantic_init_zero {n k len : Int} (hk : 2 ≤ k) :
    P082SemanticInit n k 1 (List.replicate len.toNat 0) (List.replicate len.toNat 0) := by
  intro row hr
  have he : row = 0 := by omega
  subst row
  apply semantic_zero (by omega) (by omega) <;> exact Znth_repeat 0 _ _

theorem init_previous {n k i : Int} {dp pref : List Int} (hk : 2 ≤ k)
    (hi : 1 ≤ i ∧ i ≤ n) (hn : n < P082Modulus) (h : P082InitState n k i dp pref) :
    Z.rem (Znth (P082Index k (i-1) 1) pref 0 + 1) 998244353 = i := by
  have hv : Znth (P082Index k (i-1) 1) pref 0 = i-1 := by
    by_cases he : i = 1
    · subst i
      simpa only [sub_self] using (h.2.2.2.2.2 0 1 (by omega) (by omega) (Or.inl rfl)).2
    · exact (h.2.2.2.1 (i-1) (by omega)).2
  rw [hv]
  have he : i-1+1 = i := by omega
  rw [he]
  change Int.tmod i 998244353 = i
  rw [Int.tmod_eq_emod_of_nonneg (by omega)]
  exact Int.emod_eq_of_lt (by omega) (by change n < 998244353 at hn; omega)

theorem semantic_init_step {n k i : Int} {dp pref : List Int}
    (hk : 2 ≤ k) (hi : 1 ≤ i ∧ i ≤ n) (hn : n < P082Modulus)
    (hinit : P082InitState n k i dp pref) (hsem : P082SemanticInit n k i dp pref) :
    P082SemanticInit n k (i+1) (replace_Znth (P082Index k i 1) 1 dp)
      (replace_Znth (P082Index k i 1)
        (Z.rem (Znth (P082Index k (i-1) 1) pref 0 + 1) 998244353) pref) := by
  rw [init_previous hk hi hn hinit]
  intro row hr
  have hidx := index_bounds (k:=k) (row:=i) (col:=1) (show 0 ≤ i ∧ i ≤ n by omega) (by omega)
  have hid : 0 ≤ P082Index k i 1 ∧ P082Index k i 1 < Zlength dp := by rw [hinit.1]; exact hidx
  have hip : 0 ≤ P082Index k i 1 ∧ P082Index k i 1 < Zlength pref := by rw [hinit.2.1]; exact hidx
  unfold P082SemanticCell
  by_cases he : row = i
  · subst row
    rw [Znth_replace_Znth_Same 0 dp _ _ hid, Znth_replace_Znth_Same 0 pref _ _ hip]
    have hh := semantic_one_value hk hi.1 (by omega : i < P082Modulus)
    exact ⟨hh.1.symm, hh.2.symm⟩
  · have hrow := index_bounds (k:=k) (row:=row) (col:=1)
      (show 0 ≤ row ∧ row ≤ n by omega) (by omega)
    have hne : P082Index k i 1 ≠ P082Index k row 1 := by
      intro hh; have := (index_injective (by omega) (by omega) hh).1; omega
    rw [Znth_replace_Znth_Diff 0 dp _ _ _ hid (by rw [hinit.1]; exact hrow) hne,
      Znth_replace_Znth_Diff 0 pref _ _ _ hip (by rw [hinit.2.1]; exact hrow) hne]
    exact hsem row (by omega)

theorem semantic_init_complete {n k : Int} {dp pref : List Int}
    (h : P082SemanticInit n k (n+1) dp pref) : P082SemanticColumns n k 2 dp pref := by
  intro col row hc hr
  have he : col = 1 := by omega
  subst col
  exact h row (by omega)

end CF00P082
