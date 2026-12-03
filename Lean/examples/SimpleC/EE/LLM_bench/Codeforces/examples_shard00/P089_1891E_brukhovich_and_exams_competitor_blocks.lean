import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_closed_bonus
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_structured_choice
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_block_order

namespace CF00P089
open AUXLib
noncomputable section
open Classical
set_option maxHeartbeats 500000

theorem ncard_list_members {xs : List Int} (hnd : xs.Nodup) :
    Set.ncard {i : Int | i ∈ xs}=xs.length := by
  have he : {i : Int | i ∈ xs}=(xs.toFinset : Set Int) := by
    ext i
    simp only [Set.mem_setOf_eq,Finset.mem_coe,List.mem_toFinset]
  rw [he,Set.ncard_coe_finset,List.toFinset_card_of_nodup hnd]

theorem competitor_full_blocks {a lengths sorted : List Int} (chosen : Int → Prop)
    (hc : CanonicalInteriorOneRunPrefix a (Zlength a) lengths) (hp : Permutation lengths sorted) :
    ∃ selected : List Int, selected.Sublist sorted ∧
      (Set.ncard {i : Int | FullBlockStart a chosen i} : Int)=Zlength selected ∧
      (Set.ncard {i : Int | Pairish a chosen i} : Int)+ListLib.sum selected ≤
        (Set.ncard {i : Int | (0 ≤ i ∧ i < Zlength a) ∧ chosen i} : Int) := by
  obtain ⟨blocks,hmap,hnd,hvalid,hcomplete⟩ := canonical_ordered_blocks_complete hc hp
  let allChosen : Int × Int → Prop := fun b => ∀ j, b.1 ≤ j ∧ j < b.2 → chosen j
  let bs := blocks.filter (fun b => decide (allChosen b))
  have hsub : bs.Sublist blocks := List.filter_sublist
  have hbmem : ∀ b, b ∈ bs ↔ b ∈ blocks ∧ allChosen b := by
    intro b
    simp only [bs,List.mem_filter,decide_eq_true_eq]
  have hbvalid : ∀ b ∈ bs, InteriorOneBlock a b.1 b.2 := fun b hb => hvalid b ((hbmem b).mp hb).1
  have hbnd : (bs.map Prod.fst).Nodup := hnd.sublist (hsub.map Prod.fst)
  have hfull : {i : Int | FullBlockStart a chosen i}={i : Int | i ∈ bs.map Prod.fst} := by
    ext i
    constructor
    · rintro ⟨hi,hb,hchosen⟩
      apply List.mem_map.mpr
      refine ⟨(i,hi),?_,rfl⟩
      apply (hbmem _).mpr
      exact ⟨hcomplete i hi hb (by have := hb.2.1; omega),hchosen⟩
    · intro hi
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hi
      exact ⟨b.2,hbvalid b hb,((hbmem b).mp hb).2⟩
  have hcount := structured_choice_count (pairish_selection a chosen) hbvalid hbnd
  have hchosenSub : {i : Int | StructuredChoice (Pairish a chosen) bs i} ⊆
      {i : Int | (0 ≤ i ∧ i < Zlength a) ∧ chosen i} := by
    intro i hi
    rcases hi with hpair | ⟨b,hb,hr⟩
    · have hbounds := hpair.1.1
      exact ⟨by omega,closed_chosen hpair.1⟩
    · have hv := hbvalid b hb
      have hvb := hv.1
      have hvn := hv.2.1
      exact ⟨by omega,((hbmem b).mp hb).2 i (by omega)⟩
  have hcost := Set.ncard_le_ncard hchosenSub (bounded_finite 0 (Zlength a) chosen)
  refine ⟨bs.map (fun b => b.2-b.1),?_,?_,?_⟩
  · rw [←hmap]
    exact hsub.map _
  · rw [hfull,ncard_list_members hbnd]
    change ((bs.map Prod.fst).length : Int)=((bs.map (fun b => b.2-b.1)).length : Int)
    rw [List.length_map,List.length_map]
  · omega

end
end CF00P089
