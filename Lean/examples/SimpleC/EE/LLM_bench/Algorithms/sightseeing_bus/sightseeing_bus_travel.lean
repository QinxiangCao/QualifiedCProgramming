import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_bounds
import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_sums
namespace SightseeingBus
open AUXLib SumLib MaxMinLib
noncomputable section

theorem passenger_time_nonneg {n m p:Int} {initial times origins destinations dist latest arrivals:List Int}
    (hi:SightseeingInputsBounded n m initial times origins destinations)
    (hl:LatestDepartures n m times origins latest) (hs:BusArrivalSchedule n dist latest arrivals)
    (hd:∀e,0≤e ∧ e<n-1 → 0≤Znth e dist 0) (hp:0≤p ∧ p<m) :
    0≤Znth (Znth p destinations 0-1) arrivals 0-Znth p times 0 := by
  have hb:=hi.2.2.2.2.2.2.2 p hp
  have ho:0≤Znth p origins 0-1 ∧ Znth p origins 0-1<n-1 := by omega
  have hmax:=max_default_bound (hl.2 (Znth p origins 0-1) ⟨ho.1,by omega⟩)
  have ht:Znth p times 0≤Znth (Znth p origins 0-1) latest 0 := hmax.2 p ⟨hp,by omega⟩
  have hstep:=schedule_step hs (Znth p origins 0-1) ho
  have hleft:=le_max_right (Znth (Znth p origins 0-1) arrivals 0) (Znth (Znth p origins 0-1) latest 0)
  have hd':=hd (Znth p origins 0-1) ho
  have hmono:=schedule_monotone hs hd (Znth p origins 0) (Znth p destinations 0-1)
    (by omega) (by omega) (by omega)
  rw [sub_add_cancel] at hstep
  omega

theorem optimized_travel_bound {n m k p:Int} {initial times origins destinations dist latest counts arrivals:List Int}
    (hi:SightseeingInputsBounded n m initial times origins destinations)
    (hopt:OptimizedBusState n m k initial times origins destinations dist latest counts arrivals)
    (ha:Forall (fun x:Int => x≤200000) arrivals) (hp:0≤p ∧ p<m) :
    0≤Znth (Znth p destinations 0-1) arrivals 0-Znth p times 0 ∧
      Znth (Znth p destinations 0-1) arrivals 0-Znth p times 0≤200000 := by
  have hfb:=(feasible_indexed ..).mp hopt.2.2.1
  have hb:=hi.2.2.2.2.2.2.2 p hp
  refine ⟨passenger_time_nonneg hi hopt.1 hopt.2.2.2.1 (fun e he => (hfb.2.1 e he).1) hp,?_⟩
  have hlen:=hopt.2.2.2.1.1
  have hav:=(Forall_Znth _ 0 arrivals).mp ha (Znth p destinations 0-1) (by omega)
  omega

theorem optimized_total {n m k total:Int} {initial times origins destinations dist latest counts arrivals:List Int}
    (h:OptimizedBusState n m k initial times origins destinations dist latest counts arrivals)
    (ht:PassengerTravelTotal m times destinations arrivals total) :
    SightseeingMinimumTotal n m k initial times origins destinations total := by
  obtain ⟨t,ht',hmin⟩:=h.2.2.2.2
  have he:total=t:=ht.trans ht'.symm
  rwa [he]
end
end SightseeingBus
