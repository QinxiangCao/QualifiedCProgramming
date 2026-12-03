import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_blocks_append
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_pair_counts

namespace CF00P089
open AUXLib
noncomputable section
open Classical

theorem pair_block_disjoint {a : List Int} {hi lo last center : Int} {chosen : Int → Prop}
    (hp : PairCenterSelection a hi chosen) (hc : chosen center)
    (hb : InteriorOneBlock a lo last) : center < lo-1 ∨ last < center := by
  have hv := hp.1 center hc
  rcases hv with ⟨hc0,hm,hc1,hp1,he⟩
  rcases hb with ⟨hb0,hbn,hleft,hright,hones⟩
  by_cases hl : center < lo-1
  · exact Or.inl hl
  right
  by_contra hn
  by_cases heq : center=lo-1
  · apply hp1
    apply hones
    omega
  by_cases heq' : center=last
  · apply hm
    apply hones
    omega
  exact hc1 (hones center (by omega))

theorem blocks_separated {a : List Int} {l r l' r' : Int}
    (h : InteriorOneBlock a l r) (h' : InteriorOneBlock a l' r')
    (hl : l < l') : r < l' := by
  by_contra hn
  have hv := h'.2.2.1
  apply hv
  apply h.2.2.2.2
  have := h.1
  omega

theorem block_edge {a : List Int} {lo hi j : Int}
    (h : InteriorOneBlock a lo hi) (hj : lo-1 ≤ j ∧ j < hi) : AdjacentCoprime a j := by
  refine ⟨?_,?_⟩
  · have := h.1
    have := h.2.1
    omega
  · by_cases he : j=lo-1
    · have hv := h.2.2.2.2 (j+1) (by have := h.1; omega)
      rw [hv]
      simp only [Z.gcd,Int.gcd_one_right]
      rfl
    · have hv := h.2.2.2.2 j (by omega)
      rw [hv]
      simp only [Z.gcd,Int.gcd_one_left]
      rfl

theorem profile_tail {a starts lengths : List Int} {start len : Int}
    (hl : Zlength (start::starts)=Zlength (len::lengths))
    (hm : mono_inc (start::starts))
    (hb : ∀ q, 0 ≤ q ∧ q < Zlength (len::lengths) →
      InteriorOneBlock a (Znth q (start::starts) 0) (Znth q (start::starts) 0+Znth q (len::lengths) 0)) :
    Zlength starts=Zlength lengths ∧ mono_inc starts ∧
    (∀ q, 0 ≤ q ∧ q < Zlength lengths → InteriorOneBlock a (Znth q starts 0) (Znth q starts 0+Znth q lengths 0)) ∧
    InteriorOneBlock a start (start+len) ∧
    (∀ q, 0 ≤ q ∧ q < Zlength lengths → start+len < Znth q starts 0) := by
  have hlen : Zlength starts=Zlength lengths := by simp only [Zlength_cons] at hl; omega
  have hhead := hb 0 (by simp only [Zlength_cons]; have := Zlength_nonneg lengths; omega)
  simp only [Znth0_cons] at hhead
  have htail : ∀ q, 0 ≤ q ∧ q < Zlength lengths → InteriorOneBlock a (Znth q starts 0) (Znth q starts 0+Znth q lengths 0) := by
    intro q hq
    have hh := hb (q+1) (by simp only [Zlength_cons]; omega)
    simpa only [Znth_cons 0 (q+1) start starts (by omega),Znth_cons 0 (q+1) len lengths (by omega),Int.add_sub_cancel] using hh
  refine ⟨hlen,?_,htail,hhead,?_⟩
  · intro q r hq hqr hr
    have hh := hm (q+1) (r+1) (by omega) (by omega) (by simp only [Zlength_cons]; omega)
    simpa only [Znth_cons 0 (q+1) start starts (by omega),Znth_cons 0 (r+1) start starts (by omega),Int.add_sub_cancel] using hh
  · intro q hq
    have hh := hm 0 (q+1) (by omega) (by omega) (by simp only [Zlength_cons]; omega)
    simp only [Znth0_cons,Znth_cons 0 (q+1) start starts (by omega),Int.add_sub_cancel] at hh
    exact blocks_separated hhead (htail q hq) hh

end
end CF00P089
