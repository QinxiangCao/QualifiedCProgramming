import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_bitwise
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_range_max

namespace CF09P089
open AUXLib

theorem progress_initial {entry : List Int} {n target v : Int} (ht : 1 ≤ target) :
    MaxBitAddProgress entry entry n target target v := by
  refine ⟨rfl, fun _ => covers_self (by omega), ?_⟩
  intro t ht'
  constructor
  · rintro ⟨hc, hlt⟩; have := hc.2; omega
  · intro _; rfl

theorem progress_step {entry current next : List Int} {n target cursor v : Int}
    (hc : 1 ≤ cursor ∧ cursor ≤ n) (ht : 1 ≤ target ∧ target ≤ cursor)
    (h : MaxBitAddProgress entry current n target cursor v)
    (hlen : Zlength next=Zlength current)
    (hwrite : Znth cursor next 0=max (Znth cursor entry 0) v)
    (hother : ∀ t, (1 ≤ t ∧ t ≤ n) → t ≠ cursor → Znth t next 0=Znth t current 0) :
    MaxBitAddProgress entry next n target (cursor+MaxBitLowbit cursor) v := by
  have hcov := h.2.1 hc.2
  have hinc := update_increases (by omega : 0 < cursor)
  refine ⟨hlen.trans h.1, fun _ => successor_covers (by omega) hcov, ?_⟩
  intro t htb
  constructor
  · rintro ⟨htcov, htlt⟩
    by_cases he : t=cursor
    · subst t; exact hwrite
    · rw [hother t htb he]
      have hbefore : t < cursor := by
        by_contra hn
        have hg := successor_gap (show 0 < cursor by omega) (show cursor < t ∧ t < cursor+MaxBitLowbit cursor by omega)
        have hb := htcov.1
        omega
      exact (h.2.2 t htb).1 ⟨htcov, hbefore⟩
  · intro hun
    have he : t ≠ cursor := by
      intro he
      subst t
      rcases hun with hn | hn
      · exact hn hcov
      · omega
    rw [hother t htb he]
    apply (h.2.2 t htb).2
    rcases hun with hn | hn
    · exact Or.inl hn
    · exact Or.inr (by omega)

theorem progress_write {entry current : List Int} {n target cursor v : Int}
    (hc : 1 ≤ cursor ∧ cursor ≤ n) (ht : 1 ≤ target ∧ target ≤ cursor)
    (hn : n < Zlength current) (h : MaxBitAddProgress entry current n target cursor v) :
    MaxBitAddProgress entry (replace_Znth cursor (max (Znth cursor current 0) v) current)
      n target (cursor+MaxBitLowbit cursor) v := by
  have hcur : Znth cursor current 0=Znth cursor entry 0 := (h.2.2 cursor hc).2 (Or.inr (le_refl _))
  apply progress_step hc ht h (Zlength_replace_Znth (l:=current) _ _)
  · rw [Znth_replace_Znth_Same 0 current _ _ (by omega), hcur]
  · intro t htb he
    exact Znth_replace_Znth_Diff 0 current _ _ _ (by omega) (by omega) (Ne.symm he)

theorem progress_skip {entry current : List Int} {n target cursor v : Int}
    (hc : 1 ≤ cursor ∧ cursor ≤ n) (ht : 1 ≤ target ∧ target ≤ cursor)
    (h : MaxBitAddProgress entry current n target cursor v) (hv : v ≤ Znth cursor current 0) :
    MaxBitAddProgress entry current n target (cursor+MaxBitLowbit cursor) v := by
  have hcur : Znth cursor current 0=Znth cursor entry 0 := (h.2.2 cursor hc).2 (Or.inr (le_refl _))
  apply progress_step hc ht h rfl
  · rw [←hcur, max_eq_left hv]
  · intro _ _ _; rfl

theorem rep_of_progress {m entry current : List Int} {n target cursor v : Int}
    (ht : 1 ≤ target ∧ target ≤ n) (hc : n < cursor)
    (hr : MaxBitRep m entry n) (h : MaxBitAddProgress entry current n target cursor v) :
    MaxBitRep (MaxBitInsert m target v) current n := by
  refine ⟨?_, ?_⟩
  · change Zlength (replace_Znth target (max (Znth target m 0) v) m)=n+1
    rw [Zlength_replace_Znth, hr.1]
  · intro t htb
    have hb := nodelo_bounds (show 0 < t by omega)
    have htm : 0 ≤ target ∧ target < Zlength m := by rw [hr.1]; omega
    rw [range_max_insert (by omega : 0 ≤ MaxBitNodeLo t) (by rw [hr.1]; omega) htm]
    by_cases hcov : MaxBitCovers t target
    · have hi : MaxBitNodeLo t ≤ target ∧ target < t+1 := by have := hcov.1; have := hcov.2; omega
      rw [if_pos hi, (h.2.2 t htb).1 ⟨hcov, by omega⟩, hr.2 t htb]
    · have hi : ¬(MaxBitNodeLo t ≤ target ∧ target < t+1) := by
        intro hi; exact hcov ⟨hi.1, by omega⟩
      rw [if_neg hi, (h.2.2 t htb).2 (Or.inl hcov), hr.2 t htb]

theorem query_initial (m : List Int) (target : Int) : MaxBitQueryState m target target MaxBitNeg := by
  exact (range_max_empty m (le_refl _)).symm

theorem query_step {m bit : List Int} {n target cursor acc : Int}
    (hc : 1 ≤ cursor ∧ cursor ≤ target) (ht : target ≤ n)
    (hr : MaxBitRep m bit n) (h : MaxBitQueryState m target cursor acc) :
    MaxBitQueryState m target (cursor-MaxBitLowbit cursor) (max acc (Znth cursor bit 0)) := by
  have hb := nodelo_bounds (show 0 < cursor by omega)
  change max acc (Znth cursor bit 0) = RangeMax m (cursor-MaxBitLowbit cursor+1) (target+1)
  change acc=RangeMax m (cursor+1) (target+1) at h
  rw [hr.2 cursor (by omega), h]
  change max (RangeMax m (cursor+1) (target+1)) (RangeMax m (MaxBitNodeLo cursor) (cursor+1)) =
    RangeMax m (MaxBitNodeLo cursor) (target+1)
  rw [range_max_concat m (lo:=MaxBitNodeLo cursor) (mid:=cursor+1) (hi:=target+1) (by omega) (by omega), max_comm]

end CF09P089
