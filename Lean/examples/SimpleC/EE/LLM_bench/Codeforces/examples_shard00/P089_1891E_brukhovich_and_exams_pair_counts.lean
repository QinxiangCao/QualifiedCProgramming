import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_pair_runs

namespace CF00P089
open AUXLib
noncomputable section
open Classical

theorem canonical_spaced_finite (lo hi : Int) : (CanonicalSpaced lo hi).Finite :=
  (Set.finite_Ico 0 ((hi-lo+1)/2)).image _

theorem selection_suffix_bound {a : List Int} {hi cut : Int} {chosen : Int → Prop}
    (hcut : cut ≤ hi-1) (hs : PairCenterSelection a hi chosen) :
    (Set.ncard {j : Int | chosen j ∧ cut ≤ j} : Int) ≤ (hi-cut)/2 := by
  have hb : {j : Int | chosen j ∧ cut ≤ j} ⊆ Set.Ico cut (hi-1) := by
    intro j hj
    exact ⟨hj.2,(hs.1 j hj.1).1.2⟩
  have hsep : Spaced {j : Int | chosen j ∧ cut ≤ j} := by
    intro x hx y hy hn
    exact hs.2 x y hx.1 hy.1 hn
  have hc := spaced_card_le hcut hb hsep
  have he : hi-1-cut+1=hi-cut := by omega
  simpa only [he] using hc

theorem selection_suffix_count {a : List Int} {hi cut : Int} {chosen : Int → Prop} {canon : Set Int}
    (hs : PairCenterSelection a hi chosen) (hf : canon.Finite)
    (hb : ∀ j ∈ canon, cut ≤ j) :
    (Set.ncard {j : Int | (chosen j ∧ j < cut) ∨ j ∈ canon} : Int)=
      (Set.ncard {j : Int | chosen j ∧ j < cut} : Int)+(canon.ncard : Int) := by
  have hleft : {j : Int | chosen j ∧ j < cut}.Finite := (selection_finite hs).subset (fun _ h => h.1)
  have hd : Disjoint {j : Int | chosen j ∧ j < cut} canon := by
    apply Set.disjoint_left.mpr
    intro j hj hc
    have := hj.2
    have := hb j hc
    omega
  have hc := Set.ncard_union_eq hd hleft hf
  change ({j : Int | chosen j ∧ j < cut} ∪ canon).ncard=_ at hc
  exact_mod_cast hc

theorem selection_split_count {a : List Int} {hi cut : Int} {chosen : Int → Prop}
    (hs : PairCenterSelection a hi chosen) :
    (Set.ncard {j : Int | chosen j} : Int)=
      (Set.ncard {j : Int | chosen j ∧ j < cut} : Int)+
      (Set.ncard {j : Int | chosen j ∧ cut ≤ j} : Int) :=
  split_card (selection_finite hs) cut

theorem prefix_max_bound {a : List Int} {hi savings : Int} {chosen : Int → Prop}
    (hp : PairSavingsPrefix a hi savings) (hs : PairCenterSelection a hi chosen) :
    (Set.ncard {j : Int | chosen j} : Int) ≤ savings := by
  rcases hp with ⟨best,⟨hb,hm⟩,he⟩
  have hh := hm chosen hs
  dsimp only at hh he
  rw [pair_count_all hs,pair_count_all hb] at hh
  rw [pair_count_all hb] at he
  omega

theorem prefix_witness {a : List Int} {hi savings : Int}
    (hp : PairSavingsPrefix a hi savings) :
    ∃ chosen : Int → Prop, PairCenterSelection a hi chosen ∧ (Set.ncard {j : Int | chosen j} : Int)=savings := by
  rcases hp with ⟨best,⟨hb,hm⟩,he⟩
  dsimp only at he
  rw [pair_count_all hb] at he
  exact ⟨best,hb,he⟩

theorem prefix_intro {a : List Int} {hi savings : Int} (chosen : Int → Prop)
    (hs : PairCenterSelection a hi chosen) (he : (Set.ncard {j : Int | chosen j} : Int)=savings)
    (hm : ∀ other : Int → Prop, PairCenterSelection a hi other → (Set.ncard {j : Int | other j} : Int) ≤ savings) :
    PairSavingsPrefix a hi savings := by
  refine ⟨chosen,⟨hs,?_⟩,?_⟩
  · intro other ho
    dsimp only
    rw [pair_count_all ho,pair_count_all hs,he]
    exact hm other ho
  · dsimp only
    rw [pair_count_all hs]
    exact he

end
end CF00P089
