import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_pair_phase
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_block_regions
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_extra_zero

namespace CF00P089
open AUXLib
noncomputable section
open Classical
set_option maxHeartbeats 500000

def StructuredChoice (centres : Int → Prop) (blocks : List (Int × Int)) (i : Int) : Prop :=
  centres i ∨ i ∈ BlockRegion blocks 0

theorem structured_removed {a : List Int} {centres : Int → Prop} {blocks : List (Int × Int)}
    (hn : ∀ j, 0 ≤ j ∧ j < Zlength a → 0 ≤ Znth j a 0)
    (hp : PairCenterSelection a (Zlength a) centres)
    (hb : ∀ b ∈ blocks, InteriorOneBlock a b.1 b.2) (i : Int) :
    RemovedEdge a (StructuredChoice centres blocks) i ↔
      centres i ∨ centres (i+1) ∨ i ∈ BlockRegion blocks 1 := by
  constructor
  · intro h
    rcases removed_endpoint h with hc | hc
    · rcases hc with hc | ⟨b,hb',hr⟩
      · exact Or.inl hc
      · exact Or.inr (Or.inr ⟨b,hb',by omega⟩)
    · rcases hc with hc | ⟨b,hb',hr⟩
      · exact Or.inr (Or.inl hc)
      · exact Or.inr (Or.inr ⟨b,hb',by omega⟩)
  · intro h
    rcases h with hc | hc | ⟨b,hb',hr⟩
    · have hold := (pair_removed_iff i hn hp).mpr (Or.inl hc)
      refine ⟨hold.1,fun he => hold.2 ?_⟩
      exact choice_edge_monotone (old:=centres) (new:=StructuredChoice centres blocks) hn (fun _ h => Or.inl h) he
    · have hold := (pair_removed_iff i hn hp).mpr (Or.inr hc)
      refine ⟨hold.1,fun he => hold.2 ?_⟩
      exact choice_edge_monotone (old:=centres) (new:=StructuredChoice centres blocks) hn (fun _ h => Or.inl h) he
    · have hv := hb b hb'
      refine ⟨block_edge hv hr,?_⟩
      intro he
      have hg := he.2
      by_cases hleft : i=b.1-1
      · have hright : StructuredChoice centres blocks (i+1) := Or.inr ⟨b,hb',by have := hv.1; omega⟩
        rw [if_pos hright] at hg
        by_cases hc : StructuredChoice centres blocks i
        · rw [if_pos hc] at hg
          exact (by decide : Z.gcd 0 0 ≠ 1) hg
        · rw [if_neg hc,gcd_zero_right_nonnegative (hn i (by have := hv.1; have := hv.2.1; omega))] at hg
          exact hv.2.2.1 (by simpa only [hleft] using hg)
      · have hcurr : StructuredChoice centres blocks i := Or.inr ⟨b,hb',by omega⟩
        rw [if_pos hcurr] at hg
        by_cases hlast : i+1=b.2
        · by_cases hc : StructuredChoice centres blocks (i+1)
          · rw [if_pos hc] at hg
            exact (by decide : Z.gcd 0 0 ≠ 1) hg
          · rw [if_neg hc,gcd_zero_left_nonnegative (hn (i+1) (by have := hv.1; have := hv.2.1; omega))] at hg
            exact hv.2.2.2.1 (by simpa only [hlast] using hg)
        · have hnext : StructuredChoice centres blocks (i+1) := Or.inr ⟨b,hb',by omega⟩
          rw [if_pos hnext] at hg
          exact (by decide : Z.gcd 0 0 ≠ 1) hg

theorem structured_choice_count {a : List Int} {centres : Int → Prop} {blocks : List (Int × Int)}
    (hp : PairCenterSelection a (Zlength a) centres)
    (hb : ∀ b ∈ blocks, InteriorOneBlock a b.1 b.2) (hnd : (blocks.map Prod.fst).Nodup) :
    (Set.ncard {i : Int | StructuredChoice centres blocks i} : Int)=
      (Set.ncard {i : Int | centres i} : Int)+ListLib.sum (blocks.map (fun b => b.2-b.1)) := by
  have hcf := selection_finite hp
  have hbf := block_region_finite hb (by omega : 0 ≤ (0 : Int) ∧ (0 : Int) ≤ 1)
  have hd : Disjoint {i : Int | centres i} (BlockRegion blocks 0) := by
    apply Set.disjoint_left.mpr
    intro i hi hr
    obtain ⟨b,hb',hbounds⟩ := hr
    have hh := pair_block_disjoint hp hi (hb b hb')
    omega
  have hc := Set.ncard_union_eq hd hcf hbf
  have hbc := block_region_card blocks 0 (by omega) hb hnd
  simp only [add_zero] at hbc
  change (({i : Int | centres i} ∪ BlockRegion blocks 0).ncard : Int)=_
  omega

theorem structured_removed_count {a : List Int} {centres : Int → Prop} {blocks : List (Int × Int)}
    (hn : ∀ j, 0 ≤ j ∧ j < Zlength a → 0 ≤ Znth j a 0)
    (hp : PairCenterSelection a (Zlength a) centres)
    (hb : ∀ b ∈ blocks, InteriorOneBlock a b.1 b.2) (hnd : (blocks.map Prod.fst).Nodup) :
    (Set.ncard {i : Int | RemovedEdge a (StructuredChoice centres blocks) i} : Int)=
      2*(Set.ncard {i : Int | centres i} : Int)+ListLib.sum (blocks.map (fun b => b.2-b.1+1)) := by
  obtain ⟨pedges,hpf,hpmem,hpsub,hpcard⟩ := pair_edge_set hp
  have hbf := block_region_finite hb (by omega : 0 ≤ (1 : Int) ∧ (1 : Int) ≤ 1)
  have hd : Disjoint pedges (BlockRegion blocks 1) := by
    apply Set.disjoint_left.mpr
    intro i hi hr
    obtain ⟨b,hb',hbounds⟩ := hr
    rcases (hpmem i).mp hi with hc | hc
    · have hh := pair_block_disjoint hp hc (hb b hb')
      omega
    · have hh := pair_block_disjoint hp hc (hb b hb')
      omega
  have hc := Set.ncard_union_eq hd hpf hbf
  have hbc := block_region_card blocks 1 (by omega) hb hnd
  have he : {i : Int | RemovedEdge a (StructuredChoice centres blocks) i}=pedges ∪ BlockRegion blocks 1 := by
    ext i
    rw [Set.mem_union,hpmem,or_assoc]
    exact structured_removed hn hp hb i
  rw [he]
  omega

end
end CF00P089
