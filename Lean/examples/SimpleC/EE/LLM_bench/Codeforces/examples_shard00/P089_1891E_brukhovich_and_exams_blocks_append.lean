import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_blocks

namespace CF00P089
open AUXLib
noncomputable section

theorem snoc_length (xs : List Int) (x : Int) : Zlength (xs++[x])=Zlength xs+1 := by
  rw [Zlength_app]
  rfl

theorem snoc_last (xs : List Int) (x : Int) : Znth (Zlength xs) (xs++[x]) 0=x := by
  rw [app_Znth2 0 xs [x] (Zlength xs) (le_refl _),sub_self,Znth0_cons]

theorem snoc_read {xs : List Int} {x q : Int} (hq : 0 ≤ q ∧ q < Zlength xs) :
    Znth q (xs++[x]) 0=Znth q xs 0 := ListLib.app_Znth1 0 xs [x] q hq

theorem canonical_append_closed {a lengths : List Int} {lo next : Int}
    (hp : CanonicalInteriorOneRunPrefix a lo lengths)
    (hc : InteriorOneBlock a lo next) :
    CanonicalInteriorOneRunPrefix a next (lengths++[next-lo]) := by
  rcases hp with ⟨starts,hl,hs,hb,hcomplete⟩
  have hn := Zlength_nonneg lengths
  have hlast_start : Znth (Zlength lengths) (starts++[lo]) 0=lo := by
    rw [←hl,snoc_last]
  have hstart_bound : ∀ q, 0 ≤ q ∧ q < Zlength starts → Znth q starts 0 < lo := by
    intro q hq
    have hh := hb q (by omega)
    have hb' := hh.1.1
    have he := hh.2
    omega
  refine ⟨starts++[lo],?_,?_,?_,?_⟩
  · rw [snoc_length,snoc_length,hl]
  · intro p q hp hpq hq
    rw [snoc_length] at hq
    by_cases he : q=Zlength starts
    · rw [he,snoc_last,snoc_read (show 0 ≤ p ∧ p < Zlength starts by omega)]
      exact hstart_bound p (by omega)
    · rw [snoc_read (show 0 ≤ p ∧ p < Zlength starts by omega),
        snoc_read (show 0 ≤ q ∧ q < Zlength starts by omega)]
      exact hs p q hp hpq (by omega)
  · intro q hq
    rw [snoc_length] at hq
    by_cases he : q=Zlength lengths
    · rw [he,hlast_start,snoc_last,show lo+(next-lo)=next by omega]
      exact ⟨hc,le_refl _⟩
    · rw [snoc_read (show 0 ≤ q ∧ q < Zlength starts by omega),
        snoc_read (show 0 ≤ q ∧ q < Zlength lengths by omega)]
      have hh := hb q (by omega)
      exact ⟨hh.1,by have := hh.2; have := hc.1; omega⟩
  · intro l r hblock hr
    by_cases he : r ≤ lo
    · obtain ⟨q,hq,hstart,hlen⟩ := hcomplete l r hblock he
      refine ⟨q,?_,?_,?_⟩
      · rw [snoc_length]
        omega
      · rw [snoc_read (show 0 ≤ q ∧ q < Zlength starts by omega)]
        exact hstart
      · rw [snoc_read hq]
        exact hlen
    · obtain ⟨hleft,hright⟩ := interior_new_closed hc hblock ⟨by omega,hr⟩
      refine ⟨Zlength lengths,?_,?_,?_⟩
      · rw [snoc_length]
        omega
      · rw [hlast_start]
        exact hleft.symm
      · rw [snoc_last,hleft,hright]

end
end CF00P089
