import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_choice_edges

namespace CF00P089
open AUXLib
noncomputable section
open Classical

theorem isolated_ones_propagate {a : List Int}
    (hedge : ∀ i, AdjacentCoprime a i → Znth i a 0=1 ∧ Znth (i+1) a 0=1)
    {source : Int} (hsource : 0 ≤ source ∧ source < Zlength a) (hv : Znth source a 0=1) :
    ∀ j, 0 ≤ j ∧ j < Zlength a → Znth j a 0=1 := by
  have forward : ∀ d : Nat, source+(d : Int) < Zlength a → Znth (source+(d : Int)) a 0=1 := by
    intro d
    induction d with
    | zero => intro _; simpa only [Nat.cast_zero,add_zero] using hv
    | succ d ih =>
      intro hd
      have hn : (d.succ : Int)=(d : Int)+1 := by omega
      have hprev := ih (by omega)
      have he : AdjacentCoprime a (source+(d : Int)) := by
        refine ⟨by omega,?_⟩
        rw [hprev]
        simp only [Z.gcd,Int.gcd_one_left]
        rfl
      have hh := (hedge _ he).2
      simpa only [hn,add_assoc] using hh
  have backward : ∀ d : Nat, 0 ≤ source-(d : Int) → Znth (source-(d : Int)) a 0=1 := by
    intro d
    induction d with
    | zero => intro _; simpa only [Nat.cast_zero,sub_zero] using hv
    | succ d ih =>
      intro hd
      have hn : (d.succ : Int)=(d : Int)+1 := by omega
      have hprev := ih (by omega)
      have he : AdjacentCoprime a (source-(d.succ : Int)) := by
        refine ⟨by omega,?_⟩
        have hi : source-(d.succ : Int)+1=source-(d : Int) := by omega
        rw [hi,hprev]
        simp only [Z.gcd,Int.gcd_one_right]
        rfl
      exact (hedge _ he).1
  intro j hj
  by_cases hle : source ≤ j
  · have he : source+((j-source).toNat : Int)=j := by omega
    simpa only [he] using forward (j-source).toNat (by omega)
  · have he : source-((source-j).toNat : Int)=j := by omega
    simpa only [he] using backward (source-j).toNat (by omega)

theorem sad_edge_nonone_endpoint {a : List Int} {sad : Int}
    (hnon : ∃ j, (0 ≤ j ∧ j < Zlength a) ∧ Znth j a 0 ≠ 1)
    (hs : ExamSadness a sad) (hp : 0 < sad) :
    ∃ i, AdjacentCoprime a i ∧ (Znth i a 0 ≠ 1 ∨ Znth (i+1) a 0 ≠ 1) := by
  by_contra hn
  have hedge : ∀ i, AdjacentCoprime a i → Znth i a 0=1 ∧ Znth (i+1) a 0=1 := by
    intro i hi
    constructor
    · by_contra hv
      exact hn ⟨i,hi,Or.inl hv⟩
    · by_contra hv
      exact hn ⟨i,hi,Or.inr hv⟩
  have hcard : 0 < Set.ncard {i : Int | AdjacentCoprime a i} := by
    change sad=(Set.ncard {i : Int | AdjacentCoprime a i} : Int) at hs
    omega
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (by omega : Set.ncard {i : Int | AdjacentCoprime a i} ≠ 0)
  obtain ⟨j,hj,hv⟩ := hnon
  exact hv (isolated_ones_propagate hedge (by have := hi.1; omega) (hedge i hi).1 j hj)

end
end CF00P089
