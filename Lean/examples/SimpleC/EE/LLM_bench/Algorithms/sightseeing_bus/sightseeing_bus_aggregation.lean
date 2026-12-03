import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_bounds
namespace SightseeingBus
open AUXLib SumLib MaxMinLib
noncomputable section
noncomputable local instance (P:Prop) : Decidable P := Classical.propDecidable P

theorem max_default_spec {A:Type} (P:A → Prop) (f:A → Int) (d m:Int) :
    max_value_of_subset_with_default (·≤·) P f d m ↔
      d≤m ∧ (∀a,P a → f a≤m) ∧ (m=d ∨ ∃a,P a ∧ f a=m) := by
  constructor
  · intro h
    refine ⟨(max_default_bound h).1,(max_default_bound h).2,?_⟩
    rcases h with ⟨⟨a,⟨ha,_⟩,he⟩,_⟩ | ⟨_,he⟩
    · exact Or.inr ⟨a,ha,he⟩
    · exact Or.inl he.symm
  · rintro ⟨hd,hb,he | ⟨a,ha,he⟩⟩
    · exact Or.inr ⟨fun a ha => he ▸ hb a ha,he.symm⟩
    · exact Or.inl ⟨⟨a,⟨ha,fun b hb' => he.symm ▸ hb b hb'⟩,he⟩,hd⟩

theorem max_default_congr {A:Type} {P Q:A → Prop} {f:A → Int} {d m:Int}
    (h:max_value_of_subset_with_default (·≤·) P f d m) (he:∀a,P a ↔ Q a) :
    max_value_of_subset_with_default (·≤·) Q f d m := by
  rcases (max_default_spec P f d m).mp h with ⟨hd,hb,hatt⟩
  apply (max_default_spec Q f d m).mpr
  refine ⟨hd,fun a ha => hb a ((he a).mpr ha),?_⟩
  rcases hatt with hh | ⟨a,ha,hh⟩
  · exact Or.inl hh
  · exact Or.inr ⟨a,(he a).mp ha,hh⟩

theorem max_default_add {A:Type} {P:A → Prop} {f:A → Int} {d m:Int} (a:A)
    (h:max_value_of_subset_with_default (·≤·) P f d m) :
    max_value_of_subset_with_default (·≤·) (fun x => P x ∨ x=a) f d (max m (f a)) := by
  rcases (max_default_spec P f d m).mp h with ⟨hd,hb,hatt⟩
  apply (max_default_spec _ _ _ _).mpr
  refine ⟨le_trans hd (le_max_left _ _),?_,?_⟩
  · intro x hx
    rcases hx with hp | rfl
    · exact le_trans (hb x hp) (le_max_left _ _)
    · exact le_max_right _ _
  · by_cases ha:m≤f a
    · exact Or.inr ⟨a,Or.inr rfl,(max_eq_right ha).symm⟩
    · rw [max_eq_left (by omega)]
      rcases hatt with hh | ⟨x,hx,hh⟩
      · exact Or.inl hh
      · exact Or.inr ⟨x,Or.inl hx,hh⟩

theorem latest_prefix_step {m i station old:Int} {times origins:List Int}
    (hi:0≤i ∧ i<m) (h:LatestAtStationPrefix m times origins i station old) :
    LatestAtStationPrefix m times origins (i+1) station
      (if Znth i origins 0=station+1 then max old (Znth i times 0) else old) := by
  by_cases he:Znth i origins 0=station+1
  · rw [if_pos he]
    apply max_default_congr (max_default_add i h)
    intro p
    constructor
    · rintro (⟨hp,hm,ho⟩ | rfl)
      · exact ⟨⟨hp.1,by omega⟩,hm,ho⟩
      · exact ⟨⟨hi.1,by omega⟩,hi.2,he⟩
    · rintro ⟨hp,hm,ho⟩
      by_cases hh:p=i
      · exact Or.inr hh
      · exact Or.inl ⟨⟨hp.1,by omega⟩,hm,ho⟩
  · rw [if_neg he]
    apply max_default_congr h
    intro p
    constructor
    · rintro ⟨hp,hm,ho⟩; exact ⟨⟨hp.1,by omega⟩,hm,ho⟩
    · rintro ⟨hp,hm,ho⟩
      have hh:p≠i := by intro hh; subst p; exact he ho
      exact ⟨⟨hp.1,by omega⟩,hm,ho⟩

theorem aggregation_empty (n m:Int) (times origins destinations latest counts:List Int)
    (hz:∀s,0≤s ∧ s<n → Znth s latest 0=0 ∧ Znth s counts 0=0) :
    PassengerAggregationPrefix n m times origins destinations 0 latest counts := by
  constructor
  · intro s hs
    rw [(hz s hs).1]
    exact Or.inr ⟨fun p hp => by omega,rfl⟩
  · intro s hs
    rw [(hz s hs).2,subset_indicator,sum_Z_range_empty 0 0 _ (by omega)]

theorem aggregation_complete {n m:Int} {times origins destinations latest counts:List Int}
    (hl:Zlength latest=n) (hc:Zlength counts=n)
    (h:PassengerAggregationPrefix n m times origins destinations m latest counts) :
    StationSummaryState n m times origins destinations latest counts := by
  refine ⟨⟨hl,?_⟩,hc,?_⟩
  · intro s hs
    apply max_default_congr (h.1 s hs)
    intro p
    exact ⟨fun hp => ⟨hp.1,hp.2.2⟩,fun hp => ⟨hp.1,hp.1.2,hp.2⟩⟩
  · intro s hs
    have he:=h.2 s hs
    rw [filter_redundant 0 m m _ _ (by omega)] at he
    exact he
end
end SightseeingBus
