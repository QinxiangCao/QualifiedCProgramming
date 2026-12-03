import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_pair_counts

namespace CF00P089
open AUXLib
noncomputable section
open Classical

theorem pair_selection_edges {a : List Int} {hi : Int} {chosen : Int → Prop}
    (hs : PairCenterSelection a hi chosen) :
    2*(Set.ncard {j : Int | chosen j} : Int) ≤ (Set.ncard {j : Int | AdjacentCoprime a j} : Int) := by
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
  have hef : {j : Int | AdjacentCoprime a j}.Finite := (Set.finite_Ico 0 (Zlength a-1)).subset (fun _ h => h.1)
  have hsub : t ∪ s ⊆ {j : Int | AdjacentCoprime a j} := by
    intro j hj
    rcases hj with ht | hs'
    · obtain ⟨v,hv,rfl⟩ := ht
      exact (hs.1 v hv).2.2.2.2.1
    · exact (hs.1 j hs').2.2.2.2.2
  have hc := Set.ncard_le_ncard hsub hef
  have he : t.ncard=s.ncard := Set.ncard_image_of_injective (f:=fun j : Int => j-1) s (by intro x y he; dsimp only at he; omega)
  have hu := Set.ncard_union_eq hd htf hsf
  change 2*(s.ncard : Int) ≤ _
  omega

theorem pair_savings_edge_bound {a : List Int} {sad savings : Int}
    (hp : PairSavingsPrefix a (Zlength a) savings) (he : ExamSadness a sad) :
    2*savings ≤ sad := by
  obtain ⟨chosen,hs,hc⟩ := prefix_witness hp
  have hb := pair_selection_edges hs
  change sad=(Set.ncard {j : Int | AdjacentCoprime a j} : Int) at he
  omega

theorem joint_empty {a : List Int} {sad savings limit : Int}
    (hp : PairSavingsPrefix a (Zlength a) savings) (he : ExamSadness a sad)
    (hl : limit ≤ 1) : JointPairBlockPrefix a limit sad savings [] := by
  obtain ⟨chosen,hs,hc⟩ := prefix_witness hp
  have hn : 0 ≤ savings := by omega
  have hb := pair_savings_edge_bound hp he
  have hz : Zlength ([] : List Int)=0 := rfl
  refine ⟨hp,canonical_projects (canonical_empty hl),hn,Forall.nil,?_,chosen,[],hs,?_,rfl,?_,?_,?_⟩
  · simpa only [List.map_nil,ListLib.sum,AUXLib.sum,List.foldr_nil,add_zero] using hb
  · rw [pair_count_all hs]
    exact hc
  · exact (mono_nondec_iff_increasing []).mp (mono_inc_nondec [] mono_inc_nil)
  · intro q hq
    omega
  · intro c q hc hq
    omega

end
end CF00P089
