import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_bit_state

namespace CF09P089
open AUXLib

def SentinelTable (n : Int) : List Int := List.replicate (n+1).toNat MaxBitNeg

theorem sentinel_length {n : Int} (hn : 0 ≤ n) : Zlength (SentinelTable n)=n+1 := by
  simp only [SentinelTable, Zlength, Int.ofNat_eq_coe, List.length_replicate, Int.toNat_of_nonneg (by omega : 0 ≤ n+1)]

theorem sentinel_read {n q : Int} (hq : 0 ≤ q ∧ q ≤ n) : Znth q (SentinelTable n) 0=MaxBitNeg := by
  have hn : 0 ≤ n+1 := by omega
  apply Znth_repeat_lt
  simp only [Int.ofNat_eq_coe, Int.toNat_of_nonneg hn]
  omega

theorem range_max_sentinel {m : List Int} {lo hi : Int}
    (h : ∀ q, lo ≤ q ∧ q < hi → Znth q m 0=MaxBitNeg) : RangeMax m lo hi=MaxBitNeg := by
  apply le_antisymm
  · apply range_max_le (le_refl _)
    intro q hq
    rw [h q hq]
  · exact (range_max_bounds m lo hi).1

theorem sentinel_rep {bit : List Int} {n : Int} (hn : 1 ≤ n)
    (hbit : ∀ q, 1 ≤ q ∧ q ≤ n → Znth q bit 0=MaxBitNeg) : MaxBitRep (SentinelTable n) bit n := by
  refine ⟨sentinel_length (by omega), ?_⟩
  intro t ht
  rw [hbit t ht]
  symm
  apply range_max_sentinel
  intro q hq
  have hb := nodelo_bounds (show 0 < t by omega)
  exact sentinel_read (by omega)

theorem sentinel_bit0 (a vals dp : List Int) {uniq : Int} (hu : 0 ≤ uniq) :
    Bit0Model a vals dp (SentinelTable uniq) 0 uniq := by
  refine ⟨sentinel_length hu, ?_⟩
  intro r hr
  exact ⟨fun _ hj _ => by omega, Or.inl (sentinel_read (by omega))⟩

theorem sentinel_bit1 (a vals : List Int) {uniq : Int} (hu : 0 ≤ uniq) :
    Bit1Model a vals (SentinelTable uniq) 0 uniq := by
  refine ⟨sentinel_length hu, ?_⟩
  intro r hr
  exact ⟨fun _ _ hj _ _ => by omega, Or.inl (sentinel_read (by omega))⟩

theorem clamped_prefix_zero (l : List Int) : ClampedPrefixMax l 0 0 :=
  ⟨by omega, fun _ hj => by omega, Or.inl rfl⟩
theorem clamped_best_zero (a : List Int) : ClampedBest1Upto a 0 0 :=
  ⟨by omega, fun _ _ hj _ => by omega, Or.inl rfl⟩
theorem dp0_zero (a dp : List Int) : DP0Prefix a dp 0 := fun _ hj => by omega
theorem key_zero (a c : List Int) : KeyPrefix a c 0 := fun _ hj => by omega
theorem valsraw_zero (a vals : List Int) : ValsRawPrefix a vals 0 := fun _ hj => by omega

theorem dedup_initial (sorted : List Int) : DedupState sorted sorted 0 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p q hp hpq hq; omega
  · intro p hp; omega
  · intro q hq; omega
  · intro h; omega
  · intro _ _; rfl

theorem replace_bounds {xs : List Int} {q v lo hi : Int}
    (h : ∀ i, 0 ≤ i ∧ i < Zlength xs → lo ≤ Znth i xs 0 ∧ Znth i xs 0 ≤ hi)
    (hq : 0 ≤ q ∧ q < Zlength xs) (hv : lo ≤ v ∧ v ≤ hi) :
    ∀ i, 0 ≤ i ∧ i < Zlength xs → lo ≤ Znth i (replace_Znth q v xs) 0 ∧ Znth i (replace_Znth q v xs) 0 ≤ hi := by
  intro i hi
  by_cases he : q=i
  · subst i
    rw [Znth_replace_Znth_Same 0 xs _ _ hq]
    exact hv
  · rw [Znth_replace_Znth_Diff 0 xs _ _ _ hq hi he]
    exact h i hi

end CF09P089
