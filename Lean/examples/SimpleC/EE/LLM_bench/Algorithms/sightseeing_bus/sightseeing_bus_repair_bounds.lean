import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_repair_outcome
import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_scan
namespace SightseeingBus
open AUXLib SumLib MaxMinLib
noncomputable section

theorem arrival_after_positive_edge {n edge:Int} {dist latest arrivals:List Int}
    (hs:BusArrivalSchedule n dist latest arrivals) (he:0≤edge ∧ edge<n-1)
    (hd:∀e,0≤e ∧ e<n-1 → 0≤Znth e dist 0) (hp:0<Znth edge dist 0)
    (s:Int) (hx:edge<s ∧ s<n) : 0<Znth s arrivals 0 := by
  have hzero:=schedule_monotone hs hd 0 edge (by omega) he.1 (by omega)
  rw [hs.2.1] at hzero
  have heq:=schedule_step hs edge he
  have hm:=le_max_left (Znth edge arrivals 0) (Znth edge latest 0)
  have hnext:=schedule_monotone hs hd (edge+1) s (by omega) (by omega) hx.2
  omega

theorem repair_distance_bounds {n edge:Int} {od oa nd na latest:List Int}
    (he:0≤edge ∧ edge<n-1) (hp:0<Znth edge od 0)
    (hb:∀e,0≤e ∧ e<n-1 → 0≤Znth e od 0 ∧ Znth e od 0≤100)
    (hout:ArrivalRepairOutcome n od oa nd na latest edge) :
    ∀e,0≤e ∧ e<n-1 → 0≤Znth e nd 0 ∧ Znth e nd 0≤100 := by
  rcases (repair_outcome_iff ..).mp hout with ⟨stop,hstop,hd,_⟩
  intro e hh
  have hprev:=hb e hh
  rw [hd e hh]
  split_ifs with hc
  · subst e; omega
  · exact hprev

theorem repair_arrival_bounds {n edge:Int} {od oa nd na latest:List Int}
    (he:0≤edge ∧ edge<n-1) (hp:0<Znth edge od 0)
    (hd:∀e,0≤e ∧ e<n-1 → 0≤Znth e od 0)
    (hs:BusArrivalSchedule n od latest oa)
    (hb:∀s,0≤s ∧ s<n → 0≤Znth s oa 0 ∧ Znth s oa 0≤200000)
    (hout:ArrivalRepairOutcome n od oa nd na latest edge) :
    ∀s,0≤s ∧ s<n → 0≤Znth s na 0 ∧ Znth s na 0≤200000 := by
  rcases (repair_outcome_iff ..).mp hout with ⟨stop,hstop,_,hbefore,hmid,hend⟩
  intro s hx
  have hprev:=hb s hx
  by_cases hpre:s≤edge
  · rw [hbefore s ⟨hx.1,by omega⟩]; exact hprev
  · have hpositive:=arrival_after_positive_edge hs he hd hp s ⟨by omega,hx.2⟩
    by_cases hm:s<stop
    · rw [(hmid s ⟨by omega,hm⟩).1]; omega
    · rcases hend with ⟨heq,_⟩ | ⟨_,hat,_,hafter⟩
      · omega
      · by_cases heq:s=stop
        · subst s; rw [hat]; omega
        · rw [hafter s ⟨by omega,hx.2⟩]; exact hprev

theorem feasible_repair {n edge budget:Int} {initial od oa nd na latest:List Int}
    (he:0≤edge ∧ edge<n-1) (hp:0<Znth edge od 0) (hlen:Zlength nd=n-1)
    (hf:FeasibleBoostedDistances n budget initial od)
    (hout:ArrivalRepairOutcome n od oa nd na latest edge) :
    FeasibleBoostedDistances n (budget+1) initial nd := by
  rcases (feasible_indexed n budget initial od).mp hf with ⟨_,hb,hs⟩
  rcases (repair_outcome_iff ..).mp hout with ⟨stop,hstop,hd,_⟩
  apply (feasible_indexed n (budget+1) initial nd).mpr
  refine ⟨hlen,?_,?_⟩
  · intro e hh
    have hprev:=hb e hh
    rw [hd e hh]
    split_ifs with hc
    · subst e; omega
    · exact hprev
  · have heq:SumLib.sum (fun e:Int => 0≤e ∧ e<n-1) (fun e => Znth e initial 0-Znth e nd 0)=
        SumLib.sum (fun e:Int => 0≤e ∧ e<n-1) (fun e => Znth e initial 0-Znth e od 0+(if e=edge then 1 else 0)) := by
      apply sum_Z_range_ext
      intro e hh
      rw [hd e hh]
      split_ifs <;> omega
    rw [heq,SumLib.sum_add,single_indicator 0 (n-1) edge,if_pos he]
    omega
end
end SightseeingBus
