import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_inputs
import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_bounds
namespace SightseeingBus
open AUXLib SumLib MaxMinLib
noncomputable section

theorem progress_bounds {n m k rem:Int} {initial times origins destinations dist latest counts arrivals:List Int}
    (hi:SightseeingInputsBounded n m initial times origins destinations)
    (hp:BoosterProgress n m k rem initial times origins destinations dist latest counts arrivals) :
    Forall (fun x:Int => 0≤x) dist ∧ Forall (fun x:Int => x≤100) dist ∧
    Forall (fun x:Int => 0≤x) latest ∧ Forall (fun x:Int => x≤100000) latest ∧
    Forall (fun x:Int => 0≤x) counts ∧ Forall (fun x:Int => x≤m) counts ∧
    Forall (fun x:Int => 0≤x) arrivals ∧ Forall (fun x:Int => x≤200000) arrivals := by
  have hd:=(feasible_indexed ..).mp hp.2.2.1
  have hdb:∀e,0≤e ∧ e<n-1 → 0≤Znth e dist 0 ∧ Znth e dist 0≤100 := by
    intro e he; have hh:=hd.2.1 e he; have hh':=hi.2.2.2.2.2.2.1 e he; omega
  have hl:=latest_bounds hp.1 (fun p hh => (hi.2.2.2.2.2.2.2 p hh).1.2)
  have hc:=destination_bounds hp.2.1 (by have := hi.2.1.1; omega)
  have ha:=schedule_bounds hp.2.2.2.1 hdb (fun s hs => (hl s hs).2)
  have hlenD:=hd.1
  have hlenL:=hp.1.1
  have hlenC:=hp.2.1.1
  have hlenA:=hp.2.2.2.1.1
  refine ⟨(Forall_Znth _ 0 _).mpr ?_,(Forall_Znth _ 0 _).mpr ?_,
    (Forall_Znth _ 0 _).mpr ?_,(Forall_Znth _ 0 _).mpr ?_,
    (Forall_Znth _ 0 _).mpr ?_,(Forall_Znth _ 0 _).mpr ?_,
    (Forall_Znth _ 0 _).mpr ?_,(Forall_Znth _ 0 _).mpr ?_⟩
  · intro e he; exact (hdb e (by omega)).1
  · intro e he; exact (hdb e (by omega)).2
  · intro s hs; exact (hl s (by omega)).1
  · intro s hs; exact (hl s (by omega)).2
  · intro s hs; exact (hc s (by omega)).1
  · intro s hs; exact (hc s (by omega)).2
  · intro s hs; exact (ha s (by omega)).1
  · intro s hs; have hb:=(ha s (by omega)).2; have hn:=hi.1.2; omega
end
end SightseeingBus
