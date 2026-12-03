import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_repair_bounds
import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_weighted
namespace SightseeingBus
open AUXLib SumLib MaxMinLib
noncomputable section

theorem repair_effect {n edge:Int} {od oa nd na latest:List Int}
    (he:0≤edge ∧ edge<n-1) (hout:ArrivalRepairOutcome n od oa nd na latest edge) :
    ∃finish,(edge+2≤finish ∧ finish≤n) ∧
      (∀s,edge+1≤s ∧ s<finish-1 → Znth s latest 0<Znth s oa 0) ∧
      (finish=n ∨ Znth (finish-1) oa 0≤Znth (finish-1) latest 0) ∧
      ∀s,0≤s ∧ s<n → Znth s na 0=Znth s oa 0-(if edge+1≤s ∧ s<finish then 1 else 0) := by
  rcases (repair_outcome_iff ..).mp hout with ⟨stop,hr,hd,hbefore,hmid,hend⟩
  rcases hend with ⟨hend,heffect⟩ | ⟨hstop,hat,hwait,hafter⟩
  · subst stop
    refine ⟨n,⟨by omega,le_refl _⟩,?_,Or.inl rfl,?_⟩
    · intro s hs; have hh:=hmid s ⟨hs.1,by omega⟩; omega
    · intro s hs
      by_cases hc:edge+1≤s ∧ s<n
      · rw [if_pos hc]; exact heffect s hc
      · rw [if_neg hc,Int.sub_zero]; exact hbefore s ⟨hs.1,by omega⟩
  · refine ⟨stop+1,⟨by omega,by omega⟩,?_,Or.inr ?_,?_⟩
    · intro s hs; have hh:=hmid s ⟨hs.1,by omega⟩; omega
    · rw [add_sub_cancel_right]; omega
    · intro s hs
      by_cases hc:edge+1≤s ∧ s<stop+1
      · rw [if_pos hc]
        by_cases heq:s=stop
        · subst s; exact hat
        · exact (hmid s ⟨hc.1,by omega⟩).1
      · rw [if_neg hc,Int.sub_zero]
        by_cases hb:s<edge+1
        · exact hbefore s ⟨hs.1,hb⟩
        · exact hafter s ⟨by omega,hs.2⟩

theorem repair_total {n m edge best total:Int} {od oa nd na latest counts times destinations:List Int}
    (he:0≤edge ∧ edge<n-1) (hc:DestinationCounts n m destinations counts)
    (hp:∀p,0≤p ∧ p<m → 2≤Znth p destinations 0 ∧ Znth p destinations 0≤n)
    (hb:EdgeMarginalBenefit n counts latest oa edge best)
    (hout:ArrivalRepairOutcome n od oa nd na latest edge)
    (ht:PassengerTravelTotal m times destinations oa total) :
    PassengerTravelTotal m times destinations na (total-best) := by
  obtain ⟨finish,hfinish,hbusy,hstop,heffect⟩:=repair_effect he hout
  have hb':EdgeMarginalBenefit n counts latest oa edge
      (SumLib.sum (fun s:Int => edge+1≤s ∧ s<finish) (fun s => Znth s counts 0)) := by
    exact (benefit_indexed ..).mpr ⟨finish,hfinish,hbusy,hstop,rfl⟩
  have hbest:=benefit_unique hb hb'
  have hsum:SumLib.sum (fun p:Int => 0≤p ∧ p<m)
      (fun p => Znth (Znth p destinations 0-1) na 0-Znth p times 0)=
      SumLib.sum (fun p:Int => 0≤p ∧ p<m)
        (fun p => (Znth (Znth p destinations 0-1) oa 0-Znth p times 0)-
          (if edge+1≤Znth p destinations 0-1 ∧ Znth p destinations 0-1<finish then 1 else 0)) := by
    apply sum_Z_range_ext
    intro p hh
    have hh':=hp p hh
    rw [heffect (Znth p destinations 0-1) ⟨by omega,by omega⟩]
    omega
  unfold PassengerTravelTotal at *
  rw [hsum,SumLib.sum_sub,←ht]
  have hv:=counts_interval_value hc (edge+1) finish (by omega) hfinish.2
  rw [hbest,hv]
end
end SightseeingBus
