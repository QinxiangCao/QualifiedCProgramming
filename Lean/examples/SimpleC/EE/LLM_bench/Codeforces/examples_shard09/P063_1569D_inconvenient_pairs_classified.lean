import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_enumeration
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_card
namespace CF09P063
open AUXLib SumLib MaxMinLib
noncomputable section
noncomputable local instance classifiedDecidable (P:Prop) : Decidable P := Classical.propDecidable P

def PairCountValue (groups keys:List Int) (hi:Int) : Int :=
  PairCard 0 hi (fun ij => ij.1<ij.2 ∧ Znth ij.1 groups 0=Znth ij.2 groups 0 ∧ Znth ij.1 keys 0≠Znth ij.2 keys 0)

theorem enumeration_lengths {Entry:Int×Int → Int → Int → Prop} {people:List (Int×Int)}
    {p:Int} {groups keys:List Int} (h:EnumeratesEntries Entry people p groups keys) : Zlength groups=Zlength keys := by
  obtain ⟨_,_,he,_⟩:=h
  exact he

theorem pair_count_functional {groups keys:List Int} {hi a b:Int}
    (ha:PairCountPrefix groups keys hi a) (hb:PairCountPrefix groups keys hi b) : a=b := ha.trans hb.symm

theorem classified_vertical_extend {xs ys:List Int} {people:List (Int×Int)} {p g k:Int} {vg vk hg hk:List Int}
    (hpre:Pre xs ys people) (hp:0≤p ∧ p<Zlength people)
    (hen:ClassifiedPrefix xs ys people p vg vk hg hk)
    (hc:ClassifiedCountsCorrect xs ys people p vg vk hg hk)
    (he:VerticalEntry xs ys (Znth p people (0,0)) g k) :
    ClassifiedCountsCorrect xs ys people (p+1) (vg++[g]) (vk++[k]) hg hk := by
  let oldv:=PairCountValue vg vk (Zlength vg)
  let oldh:=PairCountValue hg hk (Zlength hg)
  have hv:PairCountPrefix vg vk (Zlength vg) oldv:=rfl
  have hh:PairCountPrefix hg hk (Zlength hg) oldh:=rfl
  have hsum:=hc oldv oldh hv hh
  have ha:=pair_count_append (g:=g) (k:=k) (enumeration_lengths hen.1) hv
  have hnew:=vertical_endpoint_card hpre hp he hen.1
  intro vertical horizontal hvn hhn
  have hveq:=pair_count_functional hvn ha
  have hheq:=pair_count_functional hhn hh
  rw [pair_card_extend p (fun i j => Inconvenient xs ys (Znth i people (0,0)) (Znth j people (0,0))) hp.1,
    hnew,←hsum,hveq,hheq]
  omega

theorem classified_horizontal_extend {xs ys:List Int} {people:List (Int×Int)} {p g k:Int} {vg vk hg hk:List Int}
    (hpre:Pre xs ys people) (hp:0≤p ∧ p<Zlength people)
    (hen:ClassifiedPrefix xs ys people p vg vk hg hk)
    (hc:ClassifiedCountsCorrect xs ys people p vg vk hg hk)
    (he:HorizontalEntry xs ys (Znth p people (0,0)) g k) :
    ClassifiedCountsCorrect xs ys people (p+1) vg vk (hg++[g]) (hk++[k]) := by
  let oldv:=PairCountValue vg vk (Zlength vg)
  let oldh:=PairCountValue hg hk (Zlength hg)
  have hv:PairCountPrefix vg vk (Zlength vg) oldv:=rfl
  have hh:PairCountPrefix hg hk (Zlength hg) oldh:=rfl
  have hsum:=hc oldv oldh hv hh
  have ha:=pair_count_append (g:=g) (k:=k) (enumeration_lengths hen.2) hh
  have hnew:=horizontal_endpoint_card hpre hp he hen.2
  intro vertical horizontal hvn hhn
  have hveq:=pair_count_functional hvn hv
  have hheq:=pair_count_functional hhn ha
  rw [pair_card_extend p (fun i j => Inconvenient xs ys (Znth i people (0,0)) (Znth j people (0,0))) hp.1,
    hnew,←hsum,hveq,hheq]
  omega

theorem intersection_endpoint_zero {xs ys:List Int} {people:List (Int×Int)} {p:Int}
    (hpre:Pre xs ys people) (hp:0≤p ∧ p<Zlength people)
    (hx:(Znth p people (0,0)).1∈xs) (hy:(Znth p people (0,0)).2∈ys) :
    SumLib.sum (fun q:Int => 0≤q ∧ q<p)
      (fun q => if Inconvenient xs ys (Znth q people (0,0)) (Znth p people (0,0)) then 1 else 0)=0 := by
  apply sum_Z_range_eq_zero
  intro q hq
  rw [if_neg (intersection_second (pre_on_street hpre ⟨hq.1,by omega⟩) hx hy)]

theorem classified_intersection_extend {xs ys:List Int} {people:List (Int×Int)} {p:Int} {vg vk hg hk:List Int}
    (hpre:Pre xs ys people) (hp:0≤p ∧ p<Zlength people)
    (hc:ClassifiedCountsCorrect xs ys people p vg vk hg hk)
    (hx:(Znth p people (0,0)).1∈xs) (hy:(Znth p people (0,0)).2∈ys) :
    ClassifiedCountsCorrect xs ys people (p+1) vg vk hg hk := by
  intro vertical horizontal hv hh
  rw [pair_card_extend p (fun i j => Inconvenient xs ys (Znth i people (0,0)) (Znth j people (0,0))) hp.1,
    intersection_endpoint_zero hpre hp hx hy,Int.add_zero]
  exact hc vertical horizontal hv hh
end
end CF09P063
