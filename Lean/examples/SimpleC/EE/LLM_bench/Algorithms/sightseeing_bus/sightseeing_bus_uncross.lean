import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_clamp
namespace SightseeingBus
open AUXLib SumLib MaxMinLib
noncomputable section

theorem candidate_clamp {n m budget tc td:Int} {initial times origins destinations latest counts current candidate ac ad:List Int}
    (hi:SightseeingInputsBounded n m initial times origins destinations)
    (hl:LatestDepartures n m times origins latest) (hc:DestinationCounts n m destinations counts)
    (hfc:FeasibleBoostedDistances n budget initial current)
    (hfd:FeasibleBoostedDistances n (budget+1) initial candidate)
    (hsc:BusArrivalSchedule n current latest ac) (hsd:BusArrivalSchedule n candidate latest ad)
    (htc:PassengerTravelTotal m times destinations ac tc) (htd:PassengerTravelTotal m times destinations ad td)
    (hmin:SightseeingMinimumTotal n m budget initial times origins destinations tc)
    (hbelow:∀s,0≤s ∧ s<n → ChainIntervalDistance candidate 0 s≤ChainIntervalDistance current 0 s)
    (hend:ChainIntervalDistance current 0 (n-1)=ChainIntervalDistance candidate 0 (n-1)+1) :
    ∃nd na nt,FeasibleBoostedDistances n (budget+1) initial nd ∧ BusArrivalSchedule n nd latest na ∧
      PassengerTravelTotal m times destinations na nt ∧ ChainUnitCutPath n current nd ∧ nt≤td := by
  obtain ⟨od,nd,hfo,hfn,hclamp⟩:=clamp_exists hi.1.1 hfc hfd hend
  obtain ⟨ao,hso⟩:=schedule_exists n (by have := hi.1.1; omega) od latest
  obtain ⟨an,hsn⟩:=schedule_exists n (by have := hi.1.1; omega) nd latest
  let ot:=SumLib.sum (fun p:Int => 0≤p ∧ p<m) (fun p => Znth (Znth p destinations 0-1) ao 0-Znth p times 0)
  let nt:=SumLib.sum (fun p:Int => 0≤p ∧ p<m) (fun p => Znth (Znth p destinations 0-1) an 0-Znth p times 0)
  have hto:PassengerTravelTotal m times destinations ao ot:=rfl
  have htn:PassengerTravelTotal m times destinations an nt:=rfl
  have hp:∀p,0≤p ∧ p<m → 2≤Znth p destinations 0 ∧ Znth p destinations 0≤n := by
    intro p hh; have hb:=hi.2.2.2.2.2.2.2 p hh; omega
  have hpair:=clamp_passenger_pair hp hc hsc hsd hso hsn hclamp htc htd hto htn
  have holower:=minimum_lower hmin ⟨od,latest,ao,hl,hfo,hso,hto⟩
  refine ⟨nd,an,nt,hfn,hsn,htn,⟨?_,?_⟩,by omega⟩
  · intro s hs
    have hh:=(hclamp s hs).2
    have hb:=hbelow s hs
    omega
  · have hh:=(hclamp (n-1) ⟨by have := hi.1.1; omega,by omega⟩).2
    rw [←hend,max_self] at hh
    omega

theorem candidate_uncross {n m budget tc td:Int} {initial times origins destinations latest counts current candidate ac ad:List Int}
    (hi:SightseeingInputsBounded n m initial times origins destinations)
    (hl:LatestDepartures n m times origins latest) (hc:DestinationCounts n m destinations counts)
    (hfc:FeasibleBoostedDistances n budget initial current)
    (hfd:FeasibleBoostedDistances n (budget+1) initial candidate)
    (hsc:BusArrivalSchedule n current latest ac) (hsd:BusArrivalSchedule n candidate latest ad)
    (htc:PassengerTravelTotal m times destinations ac tc) (htd:PassengerTravelTotal m times destinations ad td)
    (hmin:SightseeingMinimumTotal n m budget initial times origins destinations tc)
    (hused:ChainIntervalDistance initial 0 (n-1)-ChainIntervalDistance current 0 (n-1)=budget)
    (hcused:ChainIntervalDistance initial 0 (n-1)-ChainIntervalDistance candidate 0 (n-1)=budget+1) :
    ∃nd na nt,FeasibleBoostedDistances n (budget+1) initial nd ∧ BusArrivalSchedule n nd latest na ∧
      PassengerTravelTotal m times destinations na nt ∧ ChainUnitCutPath n current nd ∧ nt≤td := by
  obtain ⟨dm,dj,am,aj,tm,tj,hfm,hfj,hsm,hsj,htm,htj,hpair,htpair⟩:=
    candidate_lattice hi hl hc hfc hfd hsc hsd htc htd
  rw [max_eq_right (by omega)] at hfm
  rw [min_eq_left (by omega)] at hfj
  have hjoin:=minimum_lower hmin ⟨dj,latest,aj,hl,hfj,hsj,htj⟩
  have hbelow:∀s,0≤s ∧ s<n → ChainIntervalDistance dm 0 s≤ChainIntervalDistance current 0 s := by
    intro s hs; rw [(hpair s hs).1]; exact min_le_left _ _
  have hend:ChainIntervalDistance current 0 (n-1)=ChainIntervalDistance dm 0 (n-1)+1 := by
    rw [(hpair (n-1) ⟨by have := hi.1.1; omega,by omega⟩).1]
    omega
  obtain ⟨nd,na,nt,hfn,hsn,htn,hpath,hupper⟩:=candidate_clamp hi hl hc hfc hfm hsc hsm htc htm hmin hbelow hend
  exact ⟨nd,na,nt,hfn,hsn,htn,hpath,by omega⟩
end
end SightseeingBus
