import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_counts
import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_aggregation
namespace SightseeingBus
open AUXLib SumLib MaxMinLib
noncomputable section

theorem scan_empty (counts latest arrivals:List Int) (edge:Int) :
    MarginalBenefitScan counts latest arrivals edge (edge+1) 0 := by
  apply (scan_indexed counts latest arrivals edge (edge+1) 0).mpr
  exact ⟨(sum_Z_range_empty _ _ _ (by omega)).symm,fun s hs => by omega⟩

theorem scan_step {counts latest arrivals:List Int} {edge next benefit:Int}
    (hn:edge+1≤next) (h:MarginalBenefitScan counts latest arrivals edge next benefit)
    (hbusy:Znth next latest 0<Znth next arrivals 0) :
    MarginalBenefitScan counts latest arrivals edge (next+1) (benefit+Znth next counts 0) := by
  rcases (scan_indexed counts latest arrivals edge next benefit).mp h with ⟨hs,hb⟩
  apply (scan_indexed counts latest arrivals edge (next+1) _).mpr
  constructor
  · rw [sum_Z_range_extend_right _ _ _ hn,←hs]
  · intro s hs
    by_cases he:s=next
    · exact he ▸ hbusy
    · exact hb s ⟨hs.1,by omega⟩

theorem scan_to_benefit_stop {n edge next benefit:Int} {counts latest arrivals:List Int}
    (hn:edge+1≤next ∧ next<n) (h:MarginalBenefitScan counts latest arrivals edge next benefit)
    (hstop:Znth next arrivals 0≤Znth next latest 0) :
    EdgeMarginalBenefit n counts latest arrivals edge (benefit+Znth next counts 0) := by
  rcases (scan_indexed counts latest arrivals edge next benefit).mp h with ⟨hs,hb⟩
  apply (benefit_indexed n counts latest arrivals edge _).mpr
  refine ⟨next+1,⟨by omega,by omega⟩,?_,?_,?_⟩
  · simpa only [add_sub_cancel_right] using hb
  · right; simpa only [add_sub_cancel_right] using hstop
  · rw [sum_Z_range_extend_right _ _ _ hn.1,←hs]

theorem scan_to_benefit_end {n edge benefit:Int} {counts latest arrivals:List Int}
    (he:edge<n-1) (h:MarginalBenefitScan counts latest arrivals edge n benefit) :
    EdgeMarginalBenefit n counts latest arrivals edge benefit := by
  rcases (scan_indexed counts latest arrivals edge n benefit).mp h with ⟨hs,hb⟩
  apply (benefit_indexed n counts latest arrivals edge _).mpr
  exact ⟨n,⟨by omega,le_refl _⟩,fun s hs => hb s ⟨hs.1,by omega⟩,Or.inl rfl,hs⟩

theorem benefit_unique {n edge a b:Int} {counts latest arrivals:List Int}
    (ha:EdgeMarginalBenefit n counts latest arrivals edge a)
    (hb:EdgeMarginalBenefit n counts latest arrivals edge b) : a=b := by
  rcases (benefit_indexed n counts latest arrivals edge a).mp ha with ⟨sa,hsa,hba,henda,hea⟩
  rcases (benefit_indexed n counts latest arrivals edge b).mp hb with ⟨sb,hsb,hbb,hendb,heb⟩
  have hab:¬sa<sb := by
    intro hh
    have hbusy:=hbb (sa-1) ⟨by omega,by omega⟩
    rcases henda with he | he <;> omega
  have hba':¬sb<sa := by
    intro hh
    have hbusy:=hba (sb-1) ⟨by omega,by omega⟩
    rcases hendb with he | he <;> omega
  have he:sa=sb := by omega
  rw [hea,heb,he]

theorem benefit_bounds {n m edge benefit:Int} {counts latest arrivals destinations:List Int}
    (hc:DestinationCounts n m destinations counts) (hm:0≤m) (he:0≤edge)
    (h:EdgeMarginalBenefit n counts latest arrivals edge benefit) : 0≤benefit ∧ benefit≤m := by
  rcases (benefit_indexed n counts latest arrivals edge benefit).mp h with ⟨stop,hs,_,_,hvalue⟩
  rw [hvalue]
  exact counts_interval_bounds hc hm (edge+1) stop (by omega) hs.2

theorem edge_choice_empty (n:Int) (dist counts latest arrivals:List Int) :
    EdgeChoicePrefix n dist counts latest arrivals 0 0 (-1) := by
  refine ⟨Or.inr ⟨?_,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩
  intro a ha
  have hh:=ha.1
  omega

theorem choice_selected {n i best pos:Int} {dist counts latest arrivals:List Int}
    (h:EdgeChoicePrefix n dist counts latest arrivals i best pos) (hp:0<best) :
    (0≤pos ∧ pos<i) ∧ pos<n-1 ∧ 0<Znth pos dist 0 ∧ EdgeMarginalBenefit n counts latest arrivals pos best := by
  rcases h.2 with ⟨hb,_⟩ | hgood
  · omega
  · exact hgood
end
end SightseeingBus
