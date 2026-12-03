import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_construct
import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_profile
import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_weighted
namespace SightseeingBus
open AUXLib SumLib MaxMinLib
noncomputable section

theorem profile_translate {latest:List Int} {s a:Int} {p:Int → Int}
    (h:ChainProfileArrival latest s p a) (offset:Int) :
    ChainProfileArrival latest s (fun t => p t+offset) a := by
  rcases h with hh | ⟨hs,e,henv,hval⟩
  · exact Or.inl hh
  · refine Or.inr ⟨hs,e-offset,?_,by change a=p s+offset+(e-offset); omega⟩
    have hshift:=max_default_shift henv (-offset)
    apply max_default_ext hshift (by change -p 0+-offset= -(p 0+offset); omega)
    intro t ht
    change Znth t latest 0-p t+-offset=Znth t latest 0-(p t+offset)
    omega

theorem lattice_passenger_pair {n m ta tb tm tj:Int}
    {times origins destinations counts latest a b dm dj aa ab am aj:List Int}
    (hin:∀p,0≤p ∧ p<m → 2≤Znth p destinations 0 ∧ Znth p destinations 0≤n)
    (hc:DestinationCounts n m destinations counts)
    (ha:BusArrivalSchedule n a latest aa) (hb:BusArrivalSchedule n b latest ab)
    (hm:BusArrivalSchedule n dm latest am) (hj:BusArrivalSchedule n dj latest aj)
    (hpair:ChainPrefixMeetJoin n a b dm dj)
    (hta:PassengerTravelTotal m times destinations aa ta)
    (htb:PassengerTravelTotal m times destinations ab tb)
    (htm:PassengerTravelTotal m times destinations am tm)
    (htj:PassengerTravelTotal m times destinations aj tj) : tm+tj≤ta+tb := by
  have hstation:∀s,1≤s ∧ s<n → Znth s am 0+Znth s aj 0≤Znth s aa 0+Znth s ab 0 := by
    intro s hs
    have hrs:0≤s ∧ s<n := ⟨by omega,hs.2⟩
    have pm:=closed_profile (schedule_closed hm s hrs)
    have pj:=closed_profile (schedule_closed hj s hrs)
    have pm':=profile_prefix_ext pm (q:=fun t => min (ChainIntervalDistance a 0 t) (ChainIntervalDistance b 0 t))
      (fun t ht => (hpair t ⟨ht.1,by omega⟩).1)
    have pj':=profile_prefix_ext pj (q:=fun t => max (ChainIntervalDistance a 0 t) (ChainIntervalDistance b 0 t))
      (fun t ht => (hpair t ⟨ht.1,by omega⟩).2)
    exact profile_pair (by omega) (closed_profile (schedule_closed ha s hrs))
      (closed_profile (schedule_closed hb s hrs)) pm' pj'
  have he:=sum_Z_range_le 1 n
    (fun s => Znth s counts 0*Znth s am 0+Znth s counts 0*Znth s aj 0)
    (fun s => Znth s counts 0*Znth s aa 0+Znth s counts 0*Znth s ab 0)
    (by intro s hs
        have hn:0≤Znth s counts 0 := by
          rw [hc.2 s ⟨by omega,hs.2⟩]
          exact SumLib.sum_nonneg _ _ (fun _ _ => by omega)
        have hp:=mul_le_mul_of_nonneg_left (hstation s hs) hn
        simpa only [mul_add] using hp)
  rw [SumLib.sum_add,SumLib.sum_add] at he
  have h1:=passenger_weighted hc hin hta
  have h2:=passenger_weighted hc hin htb
  have h3:=passenger_weighted hc hin htm
  have h4:=passenger_weighted hc hin htj
  omega

theorem minimum_lower {n m budget total:Int} {initial times origins destinations:List Int}
    (h:SightseeingMinimumTotal n m budget initial times origins destinations total)
    {candidate:Int} (hc:SightseeingCandidateTotal n m budget initial times origins destinations candidate) :
    total≤candidate := by
  rcases h with ⟨w,⟨_,hmin⟩,he⟩
  change w=total at he
  subst w
  exact hmin candidate hc

theorem candidate_lattice {n m ba bb ta tb:Int} {initial times origins destinations latest counts a b aa ab:List Int}
    (hi:SightseeingInputsBounded n m initial times origins destinations)
    (hl:LatestDepartures n m times origins latest) (hc:DestinationCounts n m destinations counts)
    (ha:FeasibleBoostedDistances n ba initial a) (hb:FeasibleBoostedDistances n bb initial b)
    (hsa:BusArrivalSchedule n a latest aa) (hsb:BusArrivalSchedule n b latest ab)
    (hta:PassengerTravelTotal m times destinations aa ta) (htb:PassengerTravelTotal m times destinations ab tb) :
    ∃dm dj am aj tm tj,
      FeasibleBoostedDistances n (max ba bb) initial dm ∧
      FeasibleBoostedDistances n (min ba bb) initial dj ∧
      BusArrivalSchedule n dm latest am ∧ BusArrivalSchedule n dj latest aj ∧
      PassengerTravelTotal m times destinations am tm ∧ PassengerTravelTotal m times destinations aj tj ∧
      ChainPrefixMeetJoin n a b dm dj ∧ tm+tj≤ta+tb := by
  obtain ⟨dm,dj,hfm,hfj,hpair⟩:=meet_join_exists hi.1.1 ha hb
  obtain ⟨am,hsm⟩:=schedule_exists n (by have := hi.1.1; omega) dm latest
  obtain ⟨aj,hsj⟩:=schedule_exists n (by have := hi.1.1; omega) dj latest
  let tm:=SumLib.sum (fun p:Int => 0≤p ∧ p<m) (fun p => Znth (Znth p destinations 0-1) am 0-Znth p times 0)
  let tj:=SumLib.sum (fun p:Int => 0≤p ∧ p<m) (fun p => Znth (Znth p destinations 0-1) aj 0-Znth p times 0)
  have htm:PassengerTravelTotal m times destinations am tm:=rfl
  have htj:PassengerTravelTotal m times destinations aj tj:=rfl
  refine ⟨dm,dj,am,aj,tm,tj,hfm,hfj,hsm,hsj,htm,htj,hpair,?_⟩
  apply lattice_passenger_pair (origins:=origins) ?_ hc hsa hsb hsm hsj hpair hta htb htm htj
  intro p hp
  have hh:=hi.2.2.2.2.2.2.2 p hp
  omega
end
end SightseeingBus
