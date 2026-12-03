import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_pair_spacing

namespace CF00P089
noncomputable section
open Classical

def Spaced (s : Set Int) : Prop := ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 2 ≤ |x-y|

theorem spaced_card_le {s : Set Int} {lo hi : Int} (hle : lo ≤ hi)
    (hb : s ⊆ Set.Ico lo hi) (hs : Spaced s) :
    (s.ncard : Int) ≤ (hi-lo+1)/2 := by
  let f : Int → Int := fun i => (i-lo)/2
  have hf : Set.InjOn f s := by
    intro x hx y hy he
    change (x-lo)/2=(y-lo)/2 at he
    by_contra hn
    have hd := hs x hx y hy hn
    have hab : |x-y| ≤ 1 := abs_le.mpr ⟨by omega,by omega⟩
    omega
  have hr : f '' s ⊆ Set.Ico 0 ((hi-lo+1)/2) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := hy
    have hx' : lo ≤ x ∧ x < hi := hb hx
    change 0 ≤ (x-lo)/2 ∧ (x-lo)/2 < (hi-lo+1)/2
    omega
  have hc := Set.ncard_le_ncard hr (Set.finite_Ico 0 ((hi-lo+1)/2))
  have he := Set.ncard_image_of_injOn hf
  have ht : (Set.ncard (Set.Ico 0 ((hi-lo+1)/2)) : Int)=(hi-lo+1)/2 := by
    simpa only [sub_zero] using interval_card (show 0 ≤ (hi-lo+1)/2 by omega)
  omega

def CanonicalSpaced (lo hi : Int) : Set Int :=
  (fun j : Int => lo+2*j) '' Set.Ico 0 ((hi-lo+1)/2)

theorem canonical_spaced_bounds {lo hi : Int} (hle : lo ≤ hi) :
    CanonicalSpaced lo hi ⊆ Set.Ico lo hi := by
  intro x hx
  obtain ⟨j,hj,rfl⟩ := hx
  change 0 ≤ j ∧ j < (hi-lo+1)/2 at hj
  change lo ≤ lo+2*j ∧ lo+2*j < hi
  omega

theorem canonical_spaced (lo hi : Int) : Spaced (CanonicalSpaced lo hi) := by
  intro x hx y hy hne
  obtain ⟨j,hj,rfl⟩ := hx
  obtain ⟨k,hk,rfl⟩ := hy
  change lo+2*j ≠ lo+2*k at hne
  change 2 ≤ |(lo+2*j)-(lo+2*k)|
  by_cases h : k ≤ j
  · rw [abs_of_nonneg (by omega)]
    omega
  · rw [abs_of_nonpos (by omega)]
    omega

theorem canonical_spaced_card {lo hi : Int} (hle : lo ≤ hi) :
    ((CanonicalSpaced lo hi).ncard : Int)=(hi-lo+1)/2 := by
  unfold CanonicalSpaced
  rw [Set.ncard_image_of_injective _ (show Function.Injective (fun j : Int => lo+2*j) from by intro x y he; dsimp only at he; omega)]
  simpa only [sub_zero] using interval_card (show 0 ≤ (hi-lo+1)/2 by omega)

theorem split_card {s : Set Int} (hf : s.Finite) (cut : Int) :
    (s.ncard : Int)=({i : Int | i ∈ s ∧ i < cut}.ncard : Int)+({i : Int | i ∈ s ∧ cut ≤ i}.ncard : Int) := by
  have hl : {i : Int | i ∈ s ∧ i < cut}.Finite := hf.subset (fun _ h => h.1)
  have hr : {i : Int | i ∈ s ∧ cut ≤ i}.Finite := hf.subset (fun _ h => h.1)
  have hd : Disjoint {i : Int | i ∈ s ∧ i < cut} {i : Int | i ∈ s ∧ cut ≤ i} := by
    apply Set.disjoint_left.mpr
    intro i hi hj
    have := hi.2
    have := hj.2
    omega
  have he : s={i : Int | i ∈ s ∧ i < cut} ∪ {i : Int | i ∈ s ∧ cut ≤ i} := by
    ext i
    change (i ∈ s) ↔ (i ∈ s ∧ i < cut) ∨ (i ∈ s ∧ cut ≤ i)
    constructor
    · intro hi
      by_cases h : i < cut
      · exact Or.inl ⟨hi,h⟩
      · exact Or.inr ⟨hi,by omega⟩
    · rintro (h | h) <;> exact h.1
  have hc := Set.ncard_union_eq hd hl hr
  rw [←he] at hc
  omega

end
end CF00P089
