import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_block_charge

namespace CF00P089
open AUXLib
noncomputable section
open Classical
set_option maxHeartbeats 500000

def BlockRegion (blocks : List (Int × Int)) (offset : Int) : Set Int :=
  {i | ∃ b ∈ blocks, b.1-offset ≤ i ∧ i < b.2}

theorem block_region_nil (offset : Int) : BlockRegion [] offset=∅ := by
  ext i
  simp only [BlockRegion,Set.mem_setOf_eq,List.not_mem_nil,false_and,exists_false,Set.mem_empty_iff_false]

theorem block_region_cons (b : Int × Int) (bs : List (Int × Int)) (offset : Int) :
    BlockRegion (b::bs) offset=Set.Ico (b.1-offset) b.2 ∪ BlockRegion bs offset := by
  ext i
  simp only [BlockRegion,Set.mem_setOf_eq,List.mem_cons,Set.mem_union,Set.mem_Ico]
  constructor
  · rintro ⟨c,hc,hr⟩
    rcases hc with rfl | hc
    · exact Or.inl hr
    · exact Or.inr ⟨c,hc,hr⟩
  · rintro (hi | ⟨c,hc,hr⟩)
    · exact ⟨b,Or.inl rfl,hi⟩
    · exact ⟨c,Or.inr hc,hr⟩

theorem block_region_finite {a : List Int} {blocks : List (Int × Int)} {offset : Int}
    (hb : ∀ b ∈ blocks, InteriorOneBlock a b.1 b.2) (ho : 0 ≤ offset ∧ offset ≤ 1) :
    (BlockRegion blocks offset).Finite := by
  apply (Set.finite_Ico 0 (Zlength a)).subset
  intro i hi
  obtain ⟨b,hb',hi'⟩ := hi
  have hv := hb b hb'
  have hh := hv.1
  have hn := hv.2.1
  change 0 ≤ i ∧ i < Zlength a
  omega

theorem block_region_card (blocks : List (Int × Int)) : ∀ offset : Int,
    (0 ≤ offset ∧ offset ≤ 1) →
    (∀ b ∈ blocks, InteriorOneBlock a b.1 b.2) → (blocks.map Prod.fst).Nodup →
    ((BlockRegion blocks offset).ncard : Int)=ListLib.sum (blocks.map (fun b => b.2-b.1+offset)) := by
  induction blocks with
  | nil => intro offset ho hb hnd; rw [block_region_nil,Set.ncard_empty]; rfl
  | cons b bs ih =>
    intro offset ho hb hnd
    have hhead := hb b (List.mem_cons_self ..)
    have htail : ∀ c ∈ bs, InteriorOneBlock a c.1 c.2 := fun c hc => hb c (List.mem_cons_of_mem _ hc)
    have hnd' := List.nodup_cons.mp hnd
    have hf := block_region_finite htail ho
    have hd : Disjoint (Set.Ico (b.1-offset) b.2) (BlockRegion bs offset) := by
      apply Set.disjoint_left.mpr
      intro i hi ht
      obtain ⟨c,hc,hr⟩ := ht
      have hv := htail c hc
      have hn : b.1 ≠ c.1 := by
        intro he
        apply hnd'.1
        exact List.mem_map.mpr ⟨c,hc,he.symm⟩
      by_cases he : b.1 < c.1
      · have hsep := blocks_separated hhead hv he
        have hi' : b.1-offset ≤ i ∧ i < b.2 := hi
        omega
      · have hsep := blocks_separated hv hhead (by omega)
        have hi' : b.1-offset ≤ i ∧ i < b.2 := hi
        omega
    have hc := Set.ncard_union_eq hd (Set.finite_Ico _ _) hf
    have hhcard : (Set.ncard (Set.Ico (b.1-offset) b.2) : Int)=b.2-b.1+offset := by
      have hh := hhead.1
      have hc' := interval_card (show b.1-offset ≤ b.2 by omega)
      change (Set.ncard (Set.Ico (b.1-offset) b.2) : Int)=b.2-(b.1-offset) at hc'
      omega
    have htcard := ih offset ho htail hnd'.2
    rw [block_region_cons]
    change ((Set.Ico (b.1-offset) b.2 ∪ BlockRegion bs offset).ncard : Int)=
      (b.2-b.1+offset)+ListLib.sum (bs.map (fun b => b.2-b.1+offset))
    omega

end
end CF00P089
