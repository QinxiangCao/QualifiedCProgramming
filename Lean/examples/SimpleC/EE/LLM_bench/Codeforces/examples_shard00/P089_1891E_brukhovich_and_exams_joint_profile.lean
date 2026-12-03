import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_profile_charge

namespace CF00P089
open AUXLib
noncomputable section
open Classical
set_option maxHeartbeats 500000

theorem pair_edge_set {a : List Int} {hi : Int} {chosen : Int → Prop}
    (hs : PairCenterSelection a hi chosen) :
    ∃ edges : Set Int, edges.Finite ∧
      (∀ i, i ∈ edges ↔ chosen i ∨ chosen (i+1)) ∧
      edges ⊆ {i : Int | AdjacentCoprime a i} ∧
      (edges.ncard : Int)=2*(Set.ncard {i : Int | chosen i} : Int) := by
  let s : Set Int := {j | chosen j}
  let t : Set Int := (fun j : Int => j-1) '' s
  have hsf : s.Finite := selection_finite hs
  have htf : t.Finite := hsf.image _
  have hd : Disjoint t s := by
    apply Set.disjoint_left.mpr
    intro x hx hxs
    obtain ⟨j,hj,rfl⟩ := hx
    have hh := hs.2 j (j-1) hj hxs (by omega)
    rw [show j-(j-1)=(1 : Int) by omega] at hh
    norm_num at hh
  refine ⟨t ∪ s,htf.union hsf,?_,?_,?_⟩
  · intro i
    constructor
    · intro h
      rcases h with ⟨j,hj,he⟩ | hi
      · right
        have heq : j=i+1 := by dsimp only at he; omega
        simpa only [←heq] using hj
      · exact Or.inl hi
    · intro h
      rcases h with hi | hi
      · exact Or.inr hi
      · exact Or.inl ⟨i+1,hi,by dsimp only; omega⟩
  · intro j hj
    rcases hj with ht | hs'
    · obtain ⟨v,hv,rfl⟩ := ht
      exact (hs.1 v hv).2.2.2.2.1
    · exact (hs.1 j hs').2.2.2.2.2
  · have he : t.ncard=s.ncard := Set.ncard_image_of_injective (f:=fun j : Int => j-1) s (by intro x y he; dsimp only at he; omega)
    have hu := Set.ncard_union_eq hd htf hsf
    change ((t ∪ s).ncard : Int)=2*(s.ncard : Int)
    omega

theorem canonical_joint_prefix {a lengths : List Int} {limit sad savings : Int}
    (hp : PairSavingsPrefix a (Zlength a) savings) (he : ExamSadness a sad)
    (hc : CanonicalInteriorOneRunPrefix a limit lengths) :
    JointPairBlockPrefix a limit sad savings lengths := by
  obtain ⟨chosen,hchosen,hcard⟩ := prefix_witness hp
  obtain ⟨starts,hl,hm,hblocks,hcomplete⟩ := hc
  obtain ⟨bedges,hbf,hbmem,hbcard⟩ := profile_charge_set lengths starts hl hm (fun q hq => (hblocks q hq).1)
  obtain ⟨pedges,hpf,hpmem,hpsub,hpcard⟩ := pair_edge_set hchosen
  have hdisjoint : Disjoint pedges bedges := by
    apply Set.disjoint_left.mpr
    intro i hp' hb'
    obtain ⟨q,hq,hlo,hhi⟩ := (hbmem i).mp hb'
    rcases (hpmem i).mp hp' with hx | hx
    · have hh := pair_block_disjoint hchosen hx (hblocks q hq).1
      omega
    · have hh := pair_block_disjoint hchosen hx (hblocks q hq).1
      omega
  have hsub : pedges ∪ bedges ⊆ {i : Int | AdjacentCoprime a i} := by
    intro i hi
    rcases hi with hp' | hb'
    · exact hpsub hp'
    · obtain ⟨q,hq,hlo,hhi⟩ := (hbmem i).mp hb'
      exact block_edge (hblocks q hq).1 ⟨hlo,hhi⟩
  have hef : {i : Int | AdjacentCoprime a i}.Finite := (Set.finite_Ico 0 (Zlength a-1)).subset (fun _ h => h.1)
  have hle := Set.ncard_le_ncard hsub hef
  have hu := Set.ncard_union_eq hdisjoint hpf hbf
  have hsad : sad=(Set.ncard {i : Int | AdjacentCoprime a i} : Int) := he
  have hn : 0 ≤ savings := by omega
  have hpositive : Forall (fun len => 1 ≤ len) lengths := by
    apply (Forall_Znth (fun len => 1 ≤ len) 0 lengths).mpr
    intro q hq
    have hh := (hblocks q hq).1.1
    omega
  refine ⟨hp,⟨starts,hl,(mono_nondec_iff_increasing starts).mp (mono_inc_nondec starts hm),hblocks,hcomplete⟩,hn,hpositive,?_,chosen,starts,hchosen,?_,hl,?_,hblocks,?_⟩
  · omega
  · rw [pair_count_all hchosen]
    exact hcard
  · exact (mono_nondec_iff_increasing starts).mp (mono_inc_nondec starts hm)
  · intro c q hc hq
    exact pair_block_disjoint hchosen hc (hblocks q hq).1

end
end CF00P089
