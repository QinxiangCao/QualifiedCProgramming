import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_model
import AUXLib.MonotonicList
namespace SightseeingBus
open AUXLib SumLib MaxMinLib
noncomputable section

theorem forall2_map_indexed {A B:Type} (R:A → B → Prop) (f:Int → A) (g:Int → B) (xs:List Int) :
    Forall2 R (xs.map f) (xs.map g) ↔ ∀p,p∈xs → R (f p) (g p) := by
  induction xs with
  | nil => exact ⟨fun _ p hp => False.elim (List.not_mem_nil hp),fun _ => .nil⟩
  | cons x xs ih =>
    constructor
    · intro h p hp
      cases h with
      | cons hx ht =>
        rcases List.mem_cons.mp hp with he | hm
        · exact he ▸ hx
        · exact ih.mp ht p hm
    · intro h
      exact .cons (h x (List.mem_cons_self ..)) (ih.mpr (fun p hp => h p (List.mem_cons_of_mem x hp)))

theorem forall2_range_indexed {A B:Type} (R:A → B → Prop) (f:Int → A) (g:Int → B) (lo hi:Int) :
    Forall2 R ((Zrange lo hi).map f) ((Zrange lo hi).map g) ↔
      ∀p,lo≤p ∧ p<hi → R (f p) (g p) := by
  rw [forall2_map_indexed]
  simp only [←In_Zrange]

theorem forall_prefix (P:Int → Prop) (l:List Int) (k:Int) (hk:0≤k ∧ k≤Zlength l) :
    Forall P (sublist 0 k l) ↔ ∀i,0≤i ∧ i<k → P (Znth i l 0) := by
  have hlen:Zlength (sublist 0 k l)=k := ListLib.Zlength_sublist0 k l hk
  have hnth:∀i,0≤i ∧ i<k → Znth i (sublist 0 k l) 0=Znth i l 0 :=
    fun i hi => ListLib.Znth_sublist0 0 i k l hi
  rw [Forall_Znth P 0,hlen]
  constructor
  · intro h i hi
    have he:=h i hi
    rwa [hnth i hi] at he
  · intro h i hi
    rw [hnth i hi]
    exact h i hi

theorem feasible_indexed (n budget:Int) (initial final:List Int) :
    FeasibleBoostedDistances n budget initial final ↔
      Zlength final=n-1 ∧ (∀e,0≤e ∧ e<n-1 → 0≤Znth e final 0 ∧ Znth e final 0≤Znth e initial 0) ∧
      SumLib.sum (fun e => 0≤e ∧ e<n-1) (fun e => Znth e initial 0-Znth e final 0)≤budget := by
  unfold FeasibleBoostedDistances
  rw [forall2_range_indexed]

theorem scan_indexed (counts latest arrivals:List Int) (edge next benefit:Int) :
    MarginalBenefitScan counts latest arrivals edge next benefit ↔
      benefit=SumLib.sum (fun s => edge+1≤s ∧ s<next) (fun s => Znth s counts 0) ∧
      ∀s,edge+1≤s ∧ s<next → Znth s latest 0<Znth s arrivals 0 := by
  unfold MarginalBenefitScan
  rw [forall2_range_indexed]

theorem benefit_indexed (n:Int) (counts latest arrivals:List Int) (edge benefit:Int) :
    EdgeMarginalBenefit n counts latest arrivals edge benefit ↔ ∃stop,(edge+2≤stop ∧ stop≤n) ∧
      (∀s,edge+1≤s ∧ s<stop-1 → Znth s latest 0<Znth s arrivals 0) ∧
      (stop=n ∨ Znth (stop-1) arrivals 0≤Znth (stop-1) latest 0) ∧
      benefit=SumLib.sum (fun s => edge+1≤s ∧ s<stop) (fun s => Znth s counts 0) := by
  unfold EdgeMarginalBenefit
  simp only [forall2_range_indexed]

theorem max_default_bound {A:Type} {P:A → Prop} {f:A → Int} {d m:Int}
    (h:max_value_of_subset_with_default (·≤·) P f d m) : d≤m ∧ ∀a,P a → f a≤m := by
  rcases h with ⟨⟨a,⟨ha,hbound⟩,he⟩,hd⟩ | ⟨hbound,he⟩
  · exact ⟨hd,fun a ha => he ▸ hbound a ha⟩
  · exact ⟨by omega,fun a ha => he ▸ hbound a ha⟩

theorem max_default_le {A:Type} {P:A → Prop} {f:A → Int} {d m b:Int}
    (h:max_value_of_subset_with_default (·≤·) P f d m) (hd:d≤b) (hb:∀a,P a → f a≤b) : m≤b := by
  rcases h with ⟨⟨a,⟨ha,_⟩,he⟩,_⟩ | ⟨_,he⟩
  · exact he ▸ hb a ha
  · omega

theorem departure_eq_max {arr latest:List Int} {s d:Int} (h:StationDeparture arr latest s d) :
    d=max (Znth s arr 0) (Znth s latest 0) := by
  apply le_antisymm
  · exact max_default_le h (le_max_left _ _) (fun a ha => ha ▸ le_max_right _ _)
  · have hb:=max_default_bound h
    exact max_le hb.1 (hb.2 _ rfl)

theorem departure_max (arr latest:List Int) (s:Int) :
    StationDeparture arr latest s (max (Znth s arr 0) (Znth s latest 0)) := by
  by_cases h:Znth s arr 0≤Znth s latest 0
  · rw [max_eq_right h]
    exact Or.inl ⟨⟨Znth s latest 0,⟨rfl,fun a ha => le_of_eq ha⟩,rfl⟩,h⟩
  · rw [max_eq_left (by omega)]
    exact Or.inr ⟨fun a ha => by
      change a≤Znth s arr 0
      change a=Znth s latest 0 at ha
      omega,rfl⟩
end
end SightseeingBus
