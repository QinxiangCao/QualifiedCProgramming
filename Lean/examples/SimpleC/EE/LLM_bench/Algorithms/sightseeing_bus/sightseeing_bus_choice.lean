import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_scan
namespace SightseeingBus
open AUXLib SumLib MaxMinLib
noncomputable section

theorem eligible_extend {n i:Int} {dist counts latest arrivals:List Int} {choice:Int×Int}
    (h:EligibleEdgeBenefit n dist counts latest arrivals i choice) :
    EligibleEdgeBenefit n dist counts latest arrivals (i+1) choice :=
  ⟨⟨h.1.1,by have := h.1.2; omega⟩,h.2⟩

theorem eligible_step {n i benefit:Int} {dist counts latest arrivals:List Int}
    (hi:0≤i ∧ i<n-1) (hd:0<Znth i dist 0) (hb:EdgeMarginalBenefit n counts latest arrivals i benefit)
    (choice:Int×Int) : EligibleEdgeBenefit n dist counts latest arrivals (i+1) choice ↔
      EligibleEdgeBenefit n dist counts latest arrivals i choice ∨ choice=(i,benefit) := by
  constructor
  · intro h
    by_cases he:choice.1=i
    · right
      apply Prod.ext he
      exact benefit_unique (he ▸ h.2.2.2) hb
    · exact Or.inl ⟨⟨h.1.1,by have hh:=h.1.2; omega⟩,h.2⟩
  · rintro (h | rfl)
    · exact eligible_extend h
    · exact ⟨⟨hi.1,by omega⟩,hi.2,hd,hb⟩

theorem edge_choice_step {n i best pos benefit:Int} {dist counts latest arrivals:List Int}
    (hi:0≤i ∧ i<n-1) (hd:0<Znth i dist 0) (hb:EdgeMarginalBenefit n counts latest arrivals i benefit)
    (h:EdgeChoicePrefix n dist counts latest arrivals i best pos) :
    EdgeChoicePrefix n dist counts latest arrivals (i+1) (max best benefit) (if best<benefit then i else pos) := by
  constructor
  · apply max_default_congr (max_default_add (i,benefit) h.1)
    intro x
    exact (eligible_step hi hd hb x).symm
  · by_cases hc:best<benefit
    · rw [if_pos hc,max_eq_right (by omega)]
      right
      exact ⟨⟨hi.1,by omega⟩,hi.2,hd,hb⟩
    · rw [if_neg hc,max_eq_left (by omega)]
      rcases h.2 with hh | hh
      · exact Or.inl hh
      · exact Or.inr (eligible_extend hh)

theorem edge_choice_skip {n i best pos:Int} {dist counts latest arrivals:List Int}
    (hd:Znth i dist 0≤0) (h:EdgeChoicePrefix n dist counts latest arrivals i best pos) :
    EdgeChoicePrefix n dist counts latest arrivals (i+1) best pos := by
  constructor
  · apply max_default_congr h.1
    intro x
    constructor
    · exact eligible_extend
    · intro hx
      have he:x.1≠i := by
        intro he
        have hh:=hx.2.2.1
        rw [he] at hh
        omega
      exact ⟨⟨hx.1.1,by have hh:=hx.1.2; omega⟩,hx.2⟩
  · rcases h.2 with hh | hh
    · exact Or.inl hh
    · exact Or.inr (eligible_extend hh)
end
end SightseeingBus
