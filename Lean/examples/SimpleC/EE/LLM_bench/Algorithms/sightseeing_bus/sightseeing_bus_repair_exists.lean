import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_construct
import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_repair_total
import MaxMinLib.Interface
namespace SightseeingBus
open AUXLib SumLib MaxMinLib
noncomputable section

theorem repair_exists {n edge:Int} {dist arrivals latest:List Int}
    (he:0≤edge ∧ edge<n-1) (hd:Zlength dist=n-1) :
    ∃nd na,Zlength nd=n-1 ∧ Zlength na=n ∧ ArrivalRepairOutcome n dist arrivals nd na latest edge := by
  obtain ⟨stop,hstop,hs,hmin⟩:=min_n_in_range
    (fun s => edge+1≤s ∧ (s=n ∨ Znth s arrivals 0≤Znth s latest 0)) n (by omega)
    ⟨n,⟨by omega,le_refl _⟩,by omega,Or.inl rfl⟩
  let nd:=replace_Znth edge (Znth edge dist 0-1) dist
  have hndl:Zlength nd=n-1 := (Zlength_replace_Znth dist edge _).trans hd
  obtain ⟨na,hnal,hval⟩:=indexed_list_exists n (by omega)
    (fun s => if edge+1≤s ∧ s≤stop then Znth s arrivals 0-1 else Znth s arrivals 0)
  have hbusy:∀s,edge+1≤s ∧ s<stop → Znth s latest 0<Znth s arrivals 0 := by
    intro s hr
    by_contra hh
    have hc:=hmin s ⟨by omega,by omega⟩ ⟨hr.1,Or.inr (by omega)⟩
    omega
  refine ⟨nd,na,hndl,hnal,(repair_outcome_iff ..).mpr ⟨stop,⟨hstop.1,hs.2⟩,?_,?_,?_,?_⟩⟩
  · intro e hr
    change Znth e (replace_Znth edge (Znth edge dist 0-1) dist) 0=_
    by_cases hh:e=edge
    · subst e
      rw [Znth_replace_Znth_Same 0 dist edge _ (by omega),if_pos rfl]
    · rw [Znth_replace_Znth_Diff 0 dist edge e _ (by omega) (by omega) (Ne.symm hh),if_neg hh]
  · intro s hr
    rw [hval s ⟨hr.1,by omega⟩,if_neg (by omega)]
  · intro s hr
    rw [hval s ⟨by omega,by omega⟩,if_pos ⟨hr.1,by omega⟩]
    have hb:=hbusy s hr
    exact ⟨rfl,by omega⟩
  · by_cases hn:stop=n
    · left
      refine ⟨hn,?_⟩
      intro s hr
      rw [hval s ⟨by omega,hr.2⟩,if_pos ⟨hr.1,by omega⟩]
    · right
      have hh:Znth stop arrivals 0≤Znth stop latest 0 := by
        rcases hstop.2 with he | hh
        · omega
        · exact hh
      refine ⟨by omega,?_,?_,?_⟩
      · rw [hval stop ⟨by omega,by omega⟩,if_pos ⟨hstop.1,le_refl _⟩]
      · rw [hval stop ⟨by omega,by omega⟩,if_pos ⟨hstop.1,le_refl _⟩]; omega
      · intro s hr
        rw [hval s ⟨by omega,hr.2⟩,if_neg (by omega)]
end
end SightseeingBus
