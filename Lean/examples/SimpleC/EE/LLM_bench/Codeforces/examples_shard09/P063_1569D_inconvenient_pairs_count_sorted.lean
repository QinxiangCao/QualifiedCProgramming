import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_count_arithmetic
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_heap_arrays
namespace CF09P063
open AUXLib SumLib MaxMinLib
noncomputable section
noncomputable local instance countSortedDecidable (P:Prop) : Decidable P := Classical.propDecidable P

theorem group_monotone {g k:List Int} (hs:ItemsIncreasing g k) {i j:Int}
    (hi:0≤i) (hij:i≤j) (hj:j<Zlength g) : Znth i g 0≤Znth j g 0 := by
  have hh:=hs.2 i j ⟨hi,hij,hj⟩
  rw [zip_nth hs.1 ⟨hi,by omega⟩,zip_nth hs.1 ⟨by omega,hj⟩] at hh
  unfold ItemLe at hh
  dsimp only at hh
  omega

theorem groups_separated {g k:List Int} {cut i j:Int} (hs:ItemsIncreasing g k)
    (hb:ValueRunBoundary g cut) (hi:0≤i ∧ i<cut) (hj:cut≤j ∧ j<Zlength g) : Znth i g 0≠Znth j g 0 := by
  rcases hb with he | he | ⟨hc,hne⟩
  · omega
  · omega
  · have h1:=group_monotone hs hi.1 (j:=cut-1) (by omega) (by omega)
    have h2:=group_monotone hs (i:=cut) (by omega) hj.1 hj.2
    have h3:=group_monotone hs (i:=cut-1) (j:=cut) (by omega) (by omega) hc.2
    omega

theorem key_monotone {g k:List Int} (hs:ItemsIncreasing g k) {i j:Int}
    (hi:0≤i) (hij:i≤j) (hj:j<Zlength g) (he:Znth i g 0=Znth j g 0) : Znth i k 0≤Znth j k 0 := by
  have hh:=hs.2 i j ⟨hi,hij,hj⟩
  rw [zip_nth hs.1 ⟨hi,by omega⟩,zip_nth hs.1 ⟨by omega,hj⟩] at hh
  unfold ItemLe at hh
  dsimp only at hh
  omega

theorem keys_separated {g k:List Int} {lo hi cut i j:Int} (hs:ItemsIncreasing g k)
    (hr:0≤lo ∧ lo≤hi) (hh:hi≤Zlength g) (hgroup:SameValueRange g lo hi)
    (hb:RangeRunBoundary k lo hi cut) (hi':lo≤i ∧ i<cut) (hj:cut≤j ∧ j<hi) : Znth i k 0≠Znth j k 0 := by
  rcases hb with he | he | ⟨hc,hne⟩
  · omega
  · omega
  · have hsame:∀x y,lo≤x ∧ x<hi → lo≤y ∧ y<hi → Znth x g 0=Znth y g 0 :=
      fun x y hx hy => (hgroup x hx).trans (hgroup y hy).symm
    have h1:=key_monotone hs (i:=i) (j:=cut-1) (by omega) (by omega) (by omega) (hsame _ _ ⟨hi'.1,by omega⟩ ⟨by omega,by omega⟩)
    have h2:=key_monotone hs (i:=cut) (j:=j) (by omega) hj.1 (by omega) (hsame _ _ ⟨by omega,by omega⟩ ⟨by omega,hj.2⟩)
    have h3:=key_monotone hs (i:=cut-1) (j:=cut) (by omega) (by omega) (by omega) (hsame _ _ ⟨by omega,by omega⟩ ⟨by omega,by omega⟩)
    omega

theorem same_value_extend {l:List Int} {lo hi:Int} (hs:SameValueRange l lo hi)
    (he:Znth hi l 0=Znth lo l 0) : SameValueRange l lo (hi+1) := by
  intro q hq
  by_cases hh:q<hi
  · exact hs q ⟨hq.1,hh⟩
  · have h:q=hi:=by omega
    rwa [h]

theorem rectangle_diagonal_split (lo mid hi:Int) (f:Int → Int → Int) (hr:lo≤mid ∧ mid≤hi)
    (hcross:∀i j,lo≤i ∧ i<mid → mid≤j ∧ j<hi → f i j=0)
    (hback:∀i j,mid≤i ∧ i<hi → lo≤j ∧ j<mid → f i j=0) :
    SumLib.sum (fun i:Int => lo≤i ∧ i<hi) (fun i => SumLib.sum (fun j:Int => lo≤j ∧ j<hi) (f i))=
      SumLib.sum (fun i:Int => lo≤i ∧ i<mid) (fun i => SumLib.sum (fun j:Int => lo≤j ∧ j<mid) (f i))+
      SumLib.sum (fun i:Int => mid≤i ∧ i<hi) (fun i => SumLib.sum (fun j:Int => mid≤j ∧ j<hi) (f i)) := by
  rw [sum_Z_range_split lo mid hi _ hr]
  congr 1
  · apply sum_Z_range_ext
    intro i hi'
    rw [sum_Z_range_split lo mid hi _ hr]
    have hz:=sum_Z_range_eq_zero mid hi (f i) (fun j hj => hcross i j hi' hj)
    rw [hz,Int.add_zero]
  · apply sum_Z_range_ext
    intro i hi'
    rw [sum_Z_range_split lo mid hi _ hr]
    have hz:=sum_Z_range_eq_zero lo mid (f i) (fun j hj => hback i j hi' hj)
    rw [hz,Int.zero_add]

theorem pair_count_split_run {g k:List Int} {i j before:Int} (hr:0≤i ∧ i<j) (hj:j≤Zlength g)
    (hs:ItemsIncreasing g k) (hb:ValueRunBoundary g i) (hgroup:SameValueRange g i j)
    (hc:PairCountPrefix g k i before) :
    before+PairCard i j (fun ij => ij.1<ij.2 ∧ Znth ij.1 k 0≠Znth ij.2 k 0)=
      PairCard 0 j (fun ij => ij.1<ij.2 ∧ Znth ij.1 g 0=Znth ij.2 g 0 ∧ Znth ij.1 k 0≠Znth ij.2 k 0) := by
  rw [hc,pair_card_nested,pair_card_nested,pair_card_nested]
  rw [rectangle_diagonal_split 0 i j _ ⟨hr.1,by omega⟩ (by
    intro x y hx hy
    have hne:=groups_separated hs hb hx ⟨hy.1,by omega⟩
    split_ifs with h <;> simp_all only [Prod.fst,Prod.snd] <;> tauto) (by
    intro x y hx hy
    split_ifs with h <;> dsimp only at * <;> omega)]
  congr 1
  apply sum_Z_range_ext
  intro x hx
  apply sum_Z_range_ext
  intro y hy
  have he:Znth x g 0=Znth y g 0:=(hgroup x hx).trans (hgroup y hy).symm
  split_ifs with h1 h2 h2 <;> dsimp only at * <;> tauto

theorem count_group_complete {g k:List Int} {i j total:Int} (hr:0≤i ∧ i<j) (hj:j≤Zlength g)
    (hs:ItemsIncreasing g k) (hb:ValueRunBoundary g i) (hgroup:SameValueRange g i j)
    (hc:CountGroupPhase g k i j j total) : PairCountPrefix g k j total := by
  obtain ⟨before,hbefore,ht⟩:=hc
  have he:=pair_count_split_run hr hj hs hb hgroup hbefore
  rw [unequal_card k i j (by omega)] at he
  unfold PairCountPrefix
  omega
end
end CF09P063
