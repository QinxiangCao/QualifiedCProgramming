import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_spaced

namespace CF00P089
open AUXLib
noncomputable section
open Classical

theorem run_inner {a : List Int} {hi pending j : Int}
    (h : PairRunSuffix a hi pending) (hj : hi-pending ≤ j ∧ j < hi-1) :
    NonOnePairCenter a hi j := by
  have hb := h.1
  refine ⟨by omega,h.2.1 (j-1) (by omega),h.2.1 j (by omega),h.2.1 (j+1) (by omega),
    h.2.2.1 (j-1) (by omega),h.2.2.1 j (by omega)⟩

theorem run_start_excluded {a : List Int} {hi pending height : Int}
    (h : PairRunSuffix a hi pending) : ¬NonOnePairCenter a height (hi-pending-1) := by
  intro hc
  rcases h.2.2.2 with hz | hone | hedge
  · have := hc.1
    omega
  · exact hc.2.1 hone
  · exact hedge hc.2.2.2.2.1

theorem run_extend {a : List Int} {hi pending : Int}
    (h : PairRunSuffix a hi pending) (hv : Znth hi a 0 ≠ 1) (he : AdjacentCoprime a (hi-1)) :
    PairRunSuffix a (hi+1) (pending+1) := by
  have hstart : hi+1-(pending+1)-1=hi-pending-1 := by omega
  unfold PairRunSuffix
  rw [hstart]
  refine ⟨by have := h.1; omega,?_,?_,h.2.2.2⟩
  · intro j hj
    by_cases heq : j=hi
    · simpa only [heq] using hv
    · exact h.2.1 j (by omega)
  · intro j hj
    by_cases heq : j=hi-1
    · simpa only [heq] using he
    · exact h.2.2.1 j (by omega)

theorem selection_finite {a : List Int} {hi : Int} {chosen : Int → Prop}
    (hs : PairCenterSelection a hi chosen) : {j : Int | chosen j}.Finite :=
  (Set.finite_Ico 1 (hi-1)).subset (fun j hj => (hs.1 j hj).1)

theorem selection_extend {a : List Int} {lo hi : Int} {chosen : Int → Prop}
    (hle : lo ≤ hi) (hs : PairCenterSelection a lo chosen) : PairCenterSelection a hi chosen := by
  refine ⟨?_,hs.2⟩
  intro j hj
  have hc := hs.1 j hj
  exact ⟨by have := hc.1; omega,hc.2⟩

theorem selection_restrict {a : List Int} {old hi cut : Int} {chosen : Int → Prop}
    (hcut : cut ≤ old-1) (hs : PairCenterSelection a hi chosen) :
    PairCenterSelection a old (fun j => chosen j ∧ j < cut) := by
  refine ⟨?_,fun x y hx hy hn => hs.2 x y hx.1 hy.1 hn⟩
  intro j hj
  have hc := hs.1 j hj.1
  exact ⟨by have := hc.1; have := hj.2; omega,hc.2⟩

theorem selection_suffix_replace {a : List Int} {old pending hi : Int}
    {chosen : Int → Prop} {canon : Set Int}
    (hr : PairRunSuffix a old pending) (hs : PairCenterSelection a hi chosen)
    (hcanon : ∀ j ∈ canon, old-pending ≤ j ∧ NonOnePairCenter a hi j)
    (hsep : Spaced canon) :
    PairCenterSelection a hi (fun j => (chosen j ∧ j < old-pending) ∨ j ∈ canon) := by
  have hleft : ∀ j, chosen j → j < old-pending → j ≤ old-pending-2 := by
    intro j hj hlt
    have hn : j ≠ old-pending-1 := by
      intro he
      exact run_start_excluded hr (he ▸ hs.1 j hj)
    omega
  refine ⟨?_,?_⟩
  · intro j hj
    rcases hj with hc | hc
    · exact hs.1 j hc.1
    · exact (hcanon j hc).2
  · intro x y hx hy hn
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hs.2 x y hx.1 hy.1 hn
    · have hb := hleft x hx.1 hx.2
      have hc := (hcanon y hy).1
      rw [abs_of_nonpos (by omega)]
      omega
    · have hb := hleft y hy.1 hy.2
      have hc := (hcanon x hx).1
      rw [abs_of_nonneg (by omega)]
      omega
    · exact hsep x hx y hy hn

end
end CF00P089
