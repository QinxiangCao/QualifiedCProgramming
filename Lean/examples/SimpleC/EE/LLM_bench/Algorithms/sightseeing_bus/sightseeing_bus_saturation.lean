import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_repair_exists
import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_lattice
namespace SightseeingBus
open AUXLib SumLib MaxMinLib
noncomputable section

theorem feasible_weaken {n a b:Int} {initial dist:List Int}
    (h:FeasibleBoostedDistances n a initial dist) (hab:a≤b) : FeasibleBoostedDistances n b initial dist :=
  ⟨h.1,h.2.1,le_trans h.2.2 hab⟩

theorem budget_saturated {n m budget total best pos:Int} {initial times origins destinations latest counts dist arr:List Int}
    (hi:SightseeingInputsBounded n m initial times origins destinations)
    (hl:LatestDepartures n m times origins latest) (hc:DestinationCounts n m destinations counts)
    (hf:FeasibleBoostedDistances n budget initial dist) (hs:BusArrivalSchedule n dist latest arr)
    (ht:PassengerTravelTotal m times destinations arr total)
    (hm:SightseeingMinimumTotal n m budget initial times origins destinations total)
    (hchoice:BestBoostChoice n dist counts latest arr best pos) (hb:0<best) :
    ChainIntervalDistance initial 0 (n-1)-ChainIntervalDistance dist 0 (n-1)=budget := by
  have hsel:=choice_selected hchoice hb
  have he:0≤pos ∧ pos<n-1:=hsel.1
  obtain ⟨nd,na,hnd,hna,hout⟩:=repair_exists (arrivals:=arr) (latest:=latest) he hf.1
  have hnewsch:=repair_schedule he hna hs hout
  let used:=SumLib.sum (fun e:Int => 0≤e ∧ e<n-1) (fun e => Znth e initial 0-Znth e dist 0)
  have hused:FeasibleBoostedDistances n used initial dist:=⟨hf.1,hf.2.1,le_refl _⟩
  have hnew:=feasible_repair he hsel.2.2.1 hnd hused hout
  have hp:∀p,0≤p ∧ p<m → 2≤Znth p destinations 0 ∧ Znth p destinations 0≤n := by
    intro p hh; have hb:=hi.2.2.2.2.2.2.2 p hh; omega
  have hnewt:=repair_total he hc hp hsel.2.2.2 hout ht
  have hub:used≤budget:=hf.2.2
  have heq:used=budget := by
    by_contra hnot
    have hnew':FeasibleBoostedDistances n budget initial nd:=feasible_weaken hnew (by omega)
    have hlo:=minimum_lower hm ⟨nd,latest,na,hl,hnew',hnewsch,hnewt⟩
    omega
  dsimp only [used] at heq
  rwa [reduction_prefix] at heq
end
end SightseeingBus
