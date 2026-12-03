import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_gap
namespace SightseeingBus
open AUXLib SumLib MaxMinLib
noncomputable section

theorem zero_best_gap {n m used total pos:Int} {initial times origins destinations latest counts current ac:List Int}
    (hi:SightseeingInputsBounded n m initial times origins destinations)
    (hl:LatestDepartures n m times origins latest) (hc:DestinationCounts n m destinations counts)
    (hf:FeasibleBoostedDistances n used initial current) (hs:BusArrivalSchedule n current latest ac)
    (ht:PassengerTravelTotal m times destinations ac total)
    (hm:SightseeingMinimumTotal n m used initial times origins destinations total)
    (hchoice:BestBoostChoice n current counts latest ac 0 pos)
    (hused:ChainIntervalDistance initial 0 (n-1)-ChainIntervalDistance current 0 (n-1)=used)
    (gap:Nat) : ∀cd ca ct,FeasibleBoostedDistances n (used+(gap:Int)) initial cd →
      BusArrivalSchedule n cd latest ca → PassengerTravelTotal m times destinations ca ct →
      ChainIntervalDistance initial 0 (n-1)-ChainIntervalDistance cd 0 (n-1)=used+(gap:Int) → total≤ct := by
  induction gap with
  | zero =>
    intro cd ca ct hcf hcs hct hcu
    simp only [Nat.cast_zero,Int.add_zero] at hcf
    exact minimum_lower hm ⟨cd,latest,ca,hl,hcf,hcs,hct⟩
  | succ gap ih =>
    intro cd ca ct hcf hcs hct hcu
    have hgap:used<used+(↑(gap+1):Int):=by omega
    obtain ⟨dm,dj,am,aj,tm,tj,hfm,hfj,hsm,hsj,htm,htj,hpair,htpair⟩:=
      candidate_lattice hi hl hc hf hcf hs hcs ht hct
    rw [max_eq_right (by omega)] at hfm
    rw [min_eq_left (by omega)] at hfj
    have hjlo:=minimum_lower hm ⟨dj,latest,aj,hl,hfj,hsj,htj⟩
    have hbelow:∀s,0≤s ∧ s<n → ChainIntervalDistance dm 0 s≤ChainIntervalDistance current 0 s := by
      intro s hs; rw [(hpair s hs).1]; exact min_le_left _ _
    have hmu:ChainIntervalDistance initial 0 (n-1)-ChainIntervalDistance dm 0 (n-1)=used+(↑(gap+1):Int) := by
      rw [(hpair (n-1) ⟨by have := hi.1.1; omega,by omega⟩).1]
      omega
    obtain ⟨od,nd,hfo,hfn,hclamp,hpath,hou⟩:=gap_clamp_exists hi.1.1 hf hfm hused hmu hgap hbelow
    obtain ⟨ao,hso⟩:=schedule_exists n (by have := hi.1.1; omega) od latest
    obtain ⟨an,hsn⟩:=schedule_exists n (by have := hi.1.1; omega) nd latest
    let ot:=SumLib.sum (fun p:Int => 0≤p ∧ p<m) (fun p => Znth (Znth p destinations 0-1) ao 0-Znth p times 0)
    let nt:=SumLib.sum (fun p:Int => 0≤p ∧ p<m) (fun p => Znth (Znth p destinations 0-1) an 0-Znth p times 0)
    have hto:PassengerTravelTotal m times destinations ao ot:=rfl
    have htn:PassengerTravelTotal m times destinations an nt:=rfl
    have hp:∀p,0≤p ∧ p<m → 2≤Znth p destinations 0 ∧ Znth p destinations 0≤n := by
      intro p hh; have hb:=hi.2.2.2.2.2.2.2 p hh; omega
    have hcpair:=clamp_passenger_pair hp hc hs hsm hso hsn hclamp ht htm hto htn
    have he:used+(↑(gap+1):Int)-1=used+(gap:Int):=by omega
    rw [he] at hfo hou
    have holo:=ih od ao ot hfo hso hto hou
    have hnlo:=unit_cut_lower hi hl hc hf hfn hs hsn ht htn hm hpath hchoice
    omega

theorem minimum_at_used {n m budget total:Int} {initial times origins destinations current latest arrivals:List Int}
    (hf:FeasibleBoostedDistances n budget initial current)
    (hl:LatestDepartures n m times origins latest) (hs:BusArrivalSchedule n current latest arrivals)
    (ht:PassengerTravelTotal m times destinations arrivals total)
    (hm:SightseeingMinimumTotal n m budget initial times origins destinations total) :
    SightseeingMinimumTotal n m (ChainIntervalDistance initial 0 (n-1)-ChainIntervalDistance current 0 (n-1))
      initial times origins destinations total := by
  have hub:=hf.2.2
  rw [reduction_prefix] at hub
  refine ⟨total,⟨⟨current,latest,arrivals,hl,⟨hf.1,hf.2.1,?_⟩,hs,ht⟩,?_⟩,rfl⟩
  · rw [reduction_prefix]
  · intro ct hct
    obtain ⟨cd,cl,ca,hcl,hcf,hcs,hct⟩:=hct
    exact minimum_lower hm ⟨cd,cl,ca,hcl,feasible_weaken hcf hub,hcs,hct⟩

theorem zero_best_optimized {n m budget rem pos:Int} {initial times origins destinations current latest counts arrivals:List Int}
    (hi:SightseeingInputsBounded n m initial times origins destinations)
    (hp:BoosterProgress n m budget rem initial times origins destinations current latest counts arrivals)
    (hr:0≤rem) (hchoice:BestBoostChoice n current counts latest arrivals 0 pos) :
    OptimizedBusState n m budget initial times origins destinations current latest counts arrivals := by
  obtain ⟨total,ht,hm⟩:=hp.2.2.2.2
  let used:=ChainIntervalDistance initial 0 (n-1)-ChainIntervalDistance current 0 (n-1)
  have husedf:FeasibleBoostedDistances n used initial current:=⟨hp.2.2.1.1,hp.2.2.1.2.1,by rw [reduction_prefix]⟩
  have husedmin:=minimum_at_used hp.2.2.1 hp.1 hp.2.2.2.1 ht hm
  refine ⟨hp.1,hp.2.1,feasible_weaken hp.2.2.1 (by omega),hp.2.2.2.1,total,ht,?_⟩
  refine ⟨total,⟨⟨current,latest,arrivals,hp.1,feasible_weaken hp.2.2.1 (by omega),hp.2.2.2.1,ht⟩,?_⟩,rfl⟩
  intro ct hct
  obtain ⟨cd,cl,ca,hcl,hcf,hcs,hct⟩:=hct
  have he:cl=latest:=latest_unique hcl hp.1
  subst cl
  let cu:=ChainIntervalDistance initial 0 (n-1)-ChainIntervalDistance cd 0 (n-1)
  have hcuf:FeasibleBoostedDistances n cu initial cd:=⟨hcf.1,hcf.2.1,by rw [reduction_prefix]⟩
  by_cases hsmall:cu≤used
  · exact minimum_lower husedmin ⟨cd,latest,ca,hcl,feasible_weaken hcuf hsmall,hcs,hct⟩
  · have hgap:used+((cu-used).toNat:Int)=cu:=by omega
    have hh:=zero_best_gap hi hp.1 hp.2.1 husedf hp.2.2.2.1 ht husedmin hchoice rfl
      (cu-used).toNat cd ca ct (by rw [hgap]; exact hcuf) hcs hct (by rw [hgap])
    exact hh
end
end SightseeingBus
