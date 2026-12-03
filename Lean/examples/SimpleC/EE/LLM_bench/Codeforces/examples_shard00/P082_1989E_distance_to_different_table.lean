import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_lib

namespace CF00P082
open AUXLib

theorem norm_bounds (x : Int) : 0 ≤ P082Norm x ∧ P082Norm x < P082Modulus :=
  ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩

theorem index_bounds {n k row col : Int} (hr : 0 ≤ row ∧ row ≤ n)
    (hc : 0 ≤ col ∧ col ≤ k) :
    0 ≤ P082Index k row col ∧ P082Index k row col < (n+1)*(k+1) := by
  unfold P082Index
  constructor <;> nlinarith

theorem index_injective {k r s c d : Int} (hc : 0 ≤ c ∧ c ≤ k)
    (hd : 0 ≤ d ∧ d ≤ k) (he : P082Index k r c = P082Index k s d) :
    r = s ∧ c = d := by
  unfold P082Index at he
  have hr : r = s := by
    by_contra h
    rcases lt_or_gt_of_ne h with h | h <;> nlinarith
  exact ⟨hr, by rw [hr] at he; omega⟩

theorem init_complete {n k : Int} {dp pref : List Int} (hn : 0 ≤ n)
    (h : P082InitState n k (n+1) dp pref) : P082BaseColumns n k dp pref := by
  rcases h with ⟨hd, hp, hb, done, _, hz⟩
  exact ⟨hd, hp, hb, fun row hr => done row (by omega),
    fun col hc => hz 0 col (by omega) hc (Or.inl rfl)⟩

theorem columns_start {n k col : Int} {dp pref : List Int}
    (h : P082ColumnsState n k col dp pref) : P082ColumnProgress n k col 1 dp pref :=
  ⟨h, fun _ hr => by omega⟩

theorem column_complete {n k col : Int} {dp pref : List Int}
    (h : P082ColumnProgress n k col (n+1) dp pref) :
    P082ColumnsState n k (col+1) dp pref := by
  refine ⟨h.1.1, ?_⟩
  intro c row hc hr
  by_cases he : c = col
  · subst c; exact h.2 row (by omega)
  · exact h.1.2 c row (by omega) hr

theorem semantic_start {n k col : Int} {dp pref : List Int}
    (h : P082SemanticColumns n k col dp pref)
    (hz : P082SemanticCell k 0 col dp pref) : P082SemanticProgress n k col 1 dp pref := by
  refine ⟨h, ?_⟩
  intro row hr
  have he : row = 0 := by omega
  simpa only [he] using hz

theorem semantic_complete {n k col : Int} {dp pref : List Int}
    (h : P082SemanticProgress n k col (n+1) dp pref) :
    P082SemanticColumns n k (col+1) dp pref := by
  intro c row hc hr
  by_cases he : c = col
  · subst c; exact h.2 row (by omega)
  · exact h.1 c row (by omega) hr

theorem raw_bounds {k row col : Int} {dp pref : List Int}
    (hb : ∀ q, 0 ≤ q ∧ q < Zlength dp →
      (0 ≤ Znth q dp 0 ∧ Znth q dp 0 < P082Modulus) ∧
      (0 ≤ Znth q pref 0 ∧ Znth q pref 0 < P082Modulus))
    (hprev : 0 ≤ P082Index k (row-1) (col-1) ∧ P082Index k (row-1) (col-1) < Zlength dp)
    (hprev2 : 3 ≤ row →
      0 ≤ P082Index k (row-2) (col-1) ∧ P082Index k (row-2) (col-1) < Zlength dp)
    (hsame : col = k →
      (0 ≤ P082Index k (row-1) k ∧ P082Index k (row-1) k < Zlength dp) ∧
      (3 ≤ row → 0 ≤ P082Index k (row-2) k ∧ P082Index k (row-2) k < Zlength dp)) :
    -2*P082Modulus < P082RawCell k row col dp pref ∧
      P082RawCell k row col dp pref < 2*P082Modulus := by
  have h1 := hb _ hprev
  unfold P082RawCell
  by_cases hr : 3 ≤ row
  · have h2 := hb _ (hprev2 hr)
    by_cases hc : col = k
    · have h3 := hb _ (hsame hc).1
      have h4 := hb _ ((hsame hc).2 hr)
      simp only [hc] at h1 h2
      simp only [hr, hc, ite_true]; omega
    · simp only [hr, hc, ite_true, ite_false]; omega
  · by_cases hc : col = k
    · have h3 := hb _ (hsame hc).1
      simp only [hc] at h1
      simp only [hr, hc, ite_true, ite_false]; omega
    · simp only [hr, hc, ite_false]; omega

end CF00P082
