import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_choice_edges
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_pair_counts

namespace CF00P089
open AUXLib
noncomputable section
open Classical

theorem removed_twice_choices (a : List Int) (chosen : Int → Prop) :
    (Set.ncard {i : Int | RemovedEdge a chosen i} : Int) ≤
      2*(Set.ncard {i : Int | (0 ≤ i ∧ i < Zlength a) ∧ chosen i} : Int) := by
  let s : Set Int := {i | (0 ≤ i ∧ i < Zlength a) ∧ chosen i}
  let t : Set Int := (fun i : Int => i-1) '' s
  have hf : s.Finite := bounded_finite _ _ _
  have ht : t.Finite := hf.image _
  have hsub : {i : Int | RemovedEdge a chosen i} ⊆ s ∪ t := by
    intro i hi
    have hb := hi.1.1
    rcases removed_endpoint hi with hc | hc
    · left
      exact ⟨⟨hb.1,by omega⟩,hc⟩
    · right
      exact ⟨i+1,⟨⟨by omega,by omega⟩,hc⟩,by dsimp only; omega⟩
  have he : t.ncard=s.ncard := Set.ncard_image_of_injective (f:=fun i : Int => i-1) s (by intro x y h; dsimp only at h; omega)
  have hle := Set.ncard_le_ncard hsub (hf.union ht)
  have hu := Set.ncard_union_le s t
  change _ ≤ 2*(s.ncard : Int)
  omega

theorem candidate_coarse_lower {a result : List Int} {k base sad : Int}
    (hn : ∀ j, 0 ≤ j ∧ j < Zlength a → 0 ≤ Znth j a 0)
    (hb : ExamSadness a base) (hf : SimplifiedExams a k result) (hs : ExamSadness result sad) :
    base-2*k ≤ sad := by
  obtain ⟨chosen,hbounded,hcount,hl,hv⟩ := hf
  have hvalue := (materialize_sadness hl hv).mp hs
  have hpartition := sadness_partition (chosen:=chosen) hn hb
  have hbound := removed_twice_choices a chosen
  omega

theorem finite_exact_subselection {s : Set Int} (hf : s.Finite) {count : Int}
    (hc : 0 ≤ count ∧ count ≤ (s.ncard : Int)) :
    ∃ t : Set Int, t ⊆ s ∧ t.Finite ∧ (t.ncard : Int)=count := by
  have he : hf.toFinset.card=s.ncard := Set.ncard_eq_toFinset_card s hf |>.symm
  have hn : count.toNat ≤ hf.toFinset.card := by omega
  obtain ⟨t,ht,htc⟩ := Finset.exists_subset_card_eq hn
  refine ⟨(t : Set Int),?_,t.finite_toSet,?_⟩
  · intro i hi
    exact hf.mem_toFinset.mp (ht hi)
  · rw [Set.ncard_coe_finset,htc]
    omega

theorem pair_exact_subselection {a : List Int} {hi savings count : Int}
    (hp : PairSavingsPrefix a hi savings) (hc : 0 ≤ count ∧ count ≤ savings) :
    ∃ chosen : Int → Prop, PairCenterSelection a hi chosen ∧ (Set.ncard {i : Int | chosen i} : Int)=count := by
  obtain ⟨best,hbest,hcard⟩ := prefix_witness hp
  obtain ⟨s,hsub,hf,hcount⟩ := finite_exact_subselection (selection_finite hbest) (by omega : 0 ≤ count ∧ count ≤ (Set.ncard {i : Int | best i} : Int))
  refine ⟨fun i => i ∈ s,?_,hcount⟩
  exact ⟨fun i hi => hbest.1 i (hsub hi),fun x y hx hy hn => hbest.2 x y (hsub hx) (hsub hy) hn⟩

end
end CF00P089
