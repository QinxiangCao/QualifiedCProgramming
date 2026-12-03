import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_aggregation
namespace SightseeingBus
open AUXLib SumLib MaxMinLib
noncomputable section

theorem departure_congr {a b latest:List Int} {s d:Int} (he:Znth s a 0=Znth s b 0)
    (h:StationDeparture a latest s d) : StationDeparture b latest s d := by
  unfold StationDeparture at *
  rwa [he] at h

theorem simulation_snoc {n processed next new_next:Int} {dist latest arrivals:List Int}
    (hl:Zlength arrivals=processed) (hp:0≤processed)
    (h:ArrivalSimulationPrefix n dist latest arrivals processed next)
    (hn:(next≤Znth processed latest 0 ∧ new_next=Znth processed latest 0+Znth processed dist 0) ∨
        (Znth processed latest 0≤next ∧ new_next=next+Znth processed dist 0)) :
    ArrivalSimulationPrefix n dist latest (arrivals++[next]) (processed+1) new_next := by
  have hold:∀i,0≤i ∧ i<processed → Znth i (arrivals++[next]) 0=Znth i arrivals 0 := by
    intro i hi
    have hi':0≤i ∧ i<Zlength arrivals := by omega
    exact ListLib.app_Znth1 0 arrivals [next] i hi'
  have hlast:Znth processed (arrivals++[next]) 0=next := by
    rw [app_Znth2 0 arrivals [next] processed (by omega),hl,Int.sub_self]
    rfl
  have hdep:∃d,StationDeparture (arrivals++[next]) latest processed d ∧ new_next=d+Znth processed dist 0 := by
    refine ⟨max next (Znth processed latest 0),?_,?_⟩
    · have he:=departure_max (arrivals++[next]) latest processed
      rwa [hlast] at he
    · rcases hn with ⟨hh,he⟩ | ⟨hh,he⟩
      · rwa [max_eq_right hh]
      · rwa [max_eq_left hh]
  constructor
  · intro s hs
    by_cases he:s=processed
    · subst s
      rcases h.2 with ⟨hz,hn⟩ | ⟨hp,prev,hdep,heq⟩
      · exact Or.inl ⟨hz,hlast.trans hn⟩
      · exact Or.inr ⟨hp,prev,departure_congr (hold (processed-1) ⟨by omega,by omega⟩).symm hdep,
          hlast.trans heq⟩
    · have hs':0≤s ∧ s<processed := ⟨hs.1,by omega⟩
      rcases h.1 s hs' with ⟨hz,hzero⟩ | ⟨hp,prev,hdep,heq⟩
      · exact Or.inl ⟨hz,(hold s hs').trans hzero⟩
      · exact Or.inr ⟨hp,prev,departure_congr (hold (s-1) ⟨by omega,by omega⟩).symm hdep,
          (hold s hs').trans heq⟩
  · right
    refine ⟨by omega,?_⟩
    simpa only [add_sub_cancel_right] using hdep

theorem simulation_complete {n pending:Int} {dist latest arrivals:List Int}
    (hn:0<n) (hl:Zlength arrivals=n) (h:ArrivalSimulationPrefix n dist latest arrivals n pending) :
    BusArrivalSchedule n dist latest arrivals := by
  refine ⟨hl,?_,?_⟩
  · rcases h.1 0 ⟨by omega,hn⟩ with ⟨_,he⟩ | ⟨hc,_⟩
    · exact he
    · omega
  · intro s hs
    rcases h.1 (s+1) ⟨by omega,by omega⟩ with ⟨hc,_⟩ | ⟨_,d,hd,he⟩
    · omega
    · refine ⟨d,?_,?_⟩
      · simpa only [add_sub_cancel_right] using hd
      · simpa only [add_sub_cancel_right] using he
end
end SightseeingBus
