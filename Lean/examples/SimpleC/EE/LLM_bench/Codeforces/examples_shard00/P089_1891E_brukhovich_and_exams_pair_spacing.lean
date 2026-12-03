import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_pair_breaks

namespace CF00P089
open AUXLib
noncomputable section
open Classical

theorem pair_selection_twice {a : List Int} {hi : Int} {chosen : Int → Prop}
    (hi0 : 0 ≤ hi) (hs : PairCenterSelection a hi chosen) :
    2*(Set.ncard {j : Int | chosen j} : Int) ≤ hi := by
  let s : Set Int := {j | chosen j}
  let t : Set Int := (fun j : Int => j-1) '' s
  have hsf : s.Finite := (Set.finite_Ico 0 hi).subset (by
    intro j hj
    have hb := (hs.1 j hj).1
    exact ⟨by omega,by omega⟩)
  have htf : t.Finite := hsf.image _
  have hd : Disjoint t s := by
    apply Set.disjoint_left.mpr
    intro x hx hxs
    obtain ⟨j,hj,rfl⟩ := hx
    have hh := hs.2 j (j-1) hj hxs (by omega)
    rw [show j-(j-1)=(1 : Int) by omega] at hh
    norm_num at hh
  have hsub : t ∪ s ⊆ Set.Ico 0 hi := by
    intro j hj
    rcases hj with ht | hs'
    · obtain ⟨v,hv,rfl⟩ := ht
      have hb := (hs.1 v hv).1
      change 0 ≤ v-1 ∧ v-1 < hi
      exact ⟨by omega,by omega⟩
    · have hb := (hs.1 j hs').1
      exact ⟨by omega,by omega⟩
  have hc := Set.ncard_le_ncard hsub (Set.finite_Ico 0 hi)
  have he : t.ncard=s.ncard := Set.ncard_image_of_injective (f:=fun j : Int => j-1) s (by intro x y he; dsimp only at he; omega)
  have hu := Set.ncard_union_eq hd htf hsf
  have hp : (Set.ncard (Set.Ico 0 hi) : Int)=hi := by
    simpa only [sub_zero] using interval_card hi0
  change 2*(s.ncard : Int) ≤ hi
  omega

theorem pair_prefix_twice {a : List Int} {hi savings : Int}
    (hi0 : 0 ≤ hi) (h : PairSavingsPrefix a hi savings) : 2*savings ≤ hi := by
  rcases h with ⟨chosen,⟨hs,hmax⟩,he⟩
  dsimp only at he
  rw [pair_count_all hs] at he
  have hb := pair_selection_twice hi0 hs
  omega

theorem pair_scan_start {a : List Int} {hi committed : Int}
    (hi0 : 0 ≤ hi) (h : PairSavingsPrefix a hi committed)
    (hb : hi=0 ∨ Znth (hi-1) a 0=1) :
    PairSavingsScan a (hi+1) committed 0 committed := by
  refine ⟨by omega,by omega,?_⟩
  rcases hb with he | hone
  · apply pair_prefix_no_new ?_ h
    intro hc
    have := hc.1
    omega
  · exact pair_prefix_after_one hone h

theorem pair_scan_break {a : List Int} {hi committed pending savings : Int}
    (hi0 : 0 ≤ hi) (h : PairSavingsScan a hi committed pending savings)
    (hb : ¬AdjacentCoprime a (hi-1)) : PairSavingsScan a (hi+1) savings 0 savings := by
  exact ⟨by omega,by omega,pair_prefix_noncoprime hb h.2.2⟩

end
end CF00P089
