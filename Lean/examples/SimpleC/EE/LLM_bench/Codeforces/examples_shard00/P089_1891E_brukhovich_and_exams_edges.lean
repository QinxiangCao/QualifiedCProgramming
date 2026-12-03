import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_counting

namespace CF00P089
open AUXLib MaxMinLib
noncomputable section
open Classical

theorem coprime_zero (a : List Int) : CoprimeEdgePrefixCount a 0 0 := by
  have he : {i : Int | (0 ≤ i ∧ i < 0) ∧ AdjacentCoprime a i}=∅ := by
    ext i
    simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false]
    constructor
    · intro h; have := h.1; omega
    · exact False.elim
  unfold CoprimeEdgePrefixCount
  rw [he,Set.ncard_empty]
  rfl

theorem coprime_hit {a : List Int} {i count : Int}
    (hi : 0 ≤ i) (he : AdjacentCoprime a i) (hc : CoprimeEdgePrefixCount a i count) :
    CoprimeEdgePrefixCount a (i+1) (count+1) := by
  let s : Set Int := {j | (0 ≤ j ∧ j < i) ∧ AdjacentCoprime a j}
  have hs : s.Finite := bounded_finite 0 i (AdjacentCoprime a)
  have hn : i ∉ s := by intro h; have := h.1; omega
  have heq : {j : Int | (0 ≤ j ∧ j < i+1) ∧ AdjacentCoprime a j}=insert i s := by
    ext j
    change ((0 ≤ j ∧ j < i+1) ∧ AdjacentCoprime a j) ↔ j=i ∨ ((0 ≤ j ∧ j < i) ∧ AdjacentCoprime a j)
    constructor
    · intro h
      by_cases hj : j=i
      · exact Or.inl hj
      · exact Or.inr ⟨by omega,h.2⟩
    · rintro (rfl | h)
      · exact ⟨by omega,he⟩
      · exact ⟨by have := h.1; omega,h.2⟩
  unfold CoprimeEdgePrefixCount at hc ⊢
  rw [heq,Set.ncard_insert_of_notMem hn hs,Nat.cast_add,Nat.cast_one]
  exact congrArg (fun x : Int => x+1) hc

theorem coprime_miss {a : List Int} {i count : Int}
    (he : ¬AdjacentCoprime a i) (hc : CoprimeEdgePrefixCount a i count) :
    CoprimeEdgePrefixCount a (i+1) count := by
  have heq : {j : Int | (0 ≤ j ∧ j < i+1) ∧ AdjacentCoprime a j}=
      {j : Int | (0 ≤ j ∧ j < i) ∧ AdjacentCoprime a j} := by
    ext j
    constructor
    · intro h
      have hj : j ≠ i := by intro hh; subst j; exact he h.2
      exact ⟨by have := h.1; omega,h.2⟩
    · intro h
      exact ⟨by have := h.1; omega,h.2⟩
  unfold CoprimeEdgePrefixCount at hc ⊢
  rw [heq]
  exact hc

theorem coprime_full {a : List Int} {count : Int}
    (hc : CoprimeEdgePrefixCount a (Zlength a-1) count) : ExamSadness a count := by
  have he : {i : Int | (0 ≤ i ∧ i < Zlength a-1) ∧ AdjacentCoprime a i}=
      {i : Int | (0 ≤ i ∧ i < Zlength a-1) ∧ Z.gcd (Znth i a 0) (Znth (i+1) a 0)=1} := by
    ext i
    change (_ ∧ (_ ∧ _)) ↔ (_ ∧ _)
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h⟩⟩
  unfold CoprimeEdgePrefixCount at hc
  unfold ExamSadness
  rw [←he]
  exact hc

theorem pair_zero {a : List Int} {hi : Int} (hh : hi ≤ 2) : PairSavingsPrefix a hi 0 := by
  have hnone : ∀ chosen, PairCenterSelection a hi chosen → ∀ j, ¬chosen j := by
    intro chosen hc j hj
    have hb := (hc.1 j hj).1
    omega
  have hcard : ∀ chosen, PairCenterSelection a hi chosen →
      (Set.ncard {j : Int | (1 ≤ j ∧ j < hi-1) ∧ chosen j} : Int)=0 := by
    intro chosen hc
    have he : {j : Int | (1 ≤ j ∧ j < hi-1) ∧ chosen j}=∅ := by
      ext j
      exact ⟨fun h => (hnone chosen hc j h.2).elim,False.elim⟩
    rw [he,Set.ncard_empty]
    rfl
  have hfalse : PairCenterSelection a hi (fun _ => False) := ⟨fun _ h => h.elim,fun _ _ h => h.elim⟩
  refine ⟨(fun _ => False),⟨hfalse,?_⟩,hcard _ hfalse⟩
  intro chosen hc
  dsimp only
  rw [hcard chosen hc,hcard _ hfalse]

end
end CF00P089
