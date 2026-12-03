import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_repair_model
import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_bounds
namespace SightseeingBus
open AUXLib SumLib MaxMinLib
noncomputable section

theorem repair_done {n edge:Int} {od oa nd na latest:List Int} (he:edge+1≤n)
    (hp:ArrivalRepairProgress n od oa nd na latest edge n) :
    ArrivalRepairOutcome n od oa nd na latest edge := by
  have h:=(repair_prefix_iff ..).mp hp
  apply (repair_outcome_iff ..).mpr
  exact ⟨n,⟨he,le_refl _⟩,h.1,h.2.1,h.2.2.1,Or.inl ⟨rfl,fun s hs => (h.2.2.1 s hs).1⟩⟩

theorem repair_break {n edge next:Int} {od oa nd na latest:List Int}
    (he:0≤edge ∧ edge+1≤next) (hn:next<n) (hl:Zlength na=n)
    (hp:ArrivalRepairProgress n od oa nd na latest edge next)
    (hb:Znth next na 0-1<Znth next latest 0) :
    ArrivalRepairOutcome n od oa nd (replace_Znth next (Znth next na 0-1) na) latest edge := by
  have h:=(repair_prefix_iff ..).mp hp
  have hsame:=Znth_replace_Znth_Same 0 na next (Znth next na 0-1) (by omega)
  have hdiff:∀s,0≤s ∧ s<n → s≠next →
      Znth s (replace_Znth next (Znth next na 0-1) na) 0=Znth s na 0 := by
    intro s hs hne
    exact Znth_replace_Znth_Diff 0 na next s _ (by omega) (by omega) (Ne.symm hne)
  apply (repair_outcome_iff ..).mpr
  refine ⟨next,⟨he.2,by omega⟩,h.1,?_,?_,Or.inr ⟨hn,?_,?_,?_⟩⟩
  · intro s hs
    rw [hdiff s ⟨hs.1,by omega⟩ (by omega)]
    exact h.2.1 s hs
  · intro s hs
    rw [hdiff s ⟨by omega,by omega⟩ (by omega)]
    exact h.2.2.1 s hs
  · rw [hsame,h.2.2.2 next ⟨by omega,hn⟩]
  · rw [hsame]; exact hb
  · intro s hs
    rw [hdiff s ⟨by omega,hs.2⟩ (by omega)]
    exact h.2.2.2 s ⟨by omega,hs.2⟩

theorem repair_schedule {n edge:Int} {od oa nd na latest:List Int}
    (he:0≤edge ∧ edge<n-1) (hl:Zlength na=n)
    (hold:BusArrivalSchedule n od latest oa) (hout:ArrivalRepairOutcome n od oa nd na latest edge) :
    BusArrivalSchedule n nd latest na := by
  rcases (repair_outcome_iff ..).mp hout with ⟨stop,hstop,hd,hbefore,hmid,hend⟩
  have hlow:∀s,edge<s ∧ s<n → s≤stop → Znth s na 0=Znth s oa 0-1 := by
    intro s hs hle
    by_cases hh:s<stop
    · exact (hmid s ⟨by omega,hh⟩).1
    · have heq:s=stop := by omega
      subst s
      rcases hend with ⟨hn,_⟩ | ⟨_,hh,_⟩
      · omega
      · exact hh
  have hafter:∀s,stop<s ∧ s<n → Znth s na 0=Znth s oa 0 := by
    intro s hs
    rcases hend with ⟨hn,_⟩ | ⟨_,_,_,hh⟩
    · omega
    · exact hh s ⟨by omega,hs.2⟩
  refine ⟨hl,(hbefore 0 ⟨by omega,by omega⟩).trans hold.2.1,?_⟩
  intro s hs
  refine ⟨max (Znth s na 0) (Znth s latest 0),departure_max na latest s,?_⟩
  have hstep:=schedule_step hold s hs
  rw [hd s hs]
  by_cases heq:s=edge
  · subst s
    rw [if_pos rfl,hbefore edge ⟨he.1,by omega⟩,hlow (edge+1) ⟨by omega,by omega⟩ (by omega),hstep]
    omega
  · rw [if_neg heq]
    by_cases hpre:s<edge
    · rw [hbefore s ⟨hs.1,by omega⟩,hbefore (s+1) ⟨by omega,by omega⟩]
      exact hstep
    · by_cases hactive:s<stop
      · have hm:=hmid s ⟨by omega,hactive⟩
        have ho:Znth s latest 0≤Znth s oa 0 := by omega
        rw [hlow (s+1) ⟨by omega,by omega⟩ (by omega),max_eq_left hm.2,hstep,max_eq_left ho,hm.1]
        omega
      · by_cases hlast:s=stop
        · subst s
          rcases hend with ⟨hc,_⟩ | ⟨_,heq,hbar,_⟩
          · omega
          · have ho:Znth stop oa 0≤Znth stop latest 0 := by omega
            rw [hafter (stop+1) ⟨by omega,by omega⟩,max_eq_right (by omega),hstep,max_eq_right ho]
        · rw [hafter s ⟨by omega,by omega⟩,hafter (s+1) ⟨by omega,by omega⟩]
          exact hstep
end
end SightseeingBus
