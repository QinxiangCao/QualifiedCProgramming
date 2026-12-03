import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_arrays
namespace SightseeingBus
open AUXLib SumLib MaxMinLib
noncomputable section

def RepairPrefix (n:Int) (old_dist old_arrivals new_dist new_arrivals latest:List Int)
    (edge next:Int) : Prop :=
  (∀e,0≤e ∧ e<n-1 → Znth e new_dist 0=if e=edge then Znth e old_dist 0-1 else Znth e old_dist 0) ∧
  (∀s,0≤s ∧ s<edge+1 → Znth s new_arrivals 0=Znth s old_arrivals 0) ∧
  (∀s,edge+1≤s ∧ s<next → Znth s new_arrivals 0=Znth s old_arrivals 0-1 ∧ Znth s latest 0≤Znth s new_arrivals 0) ∧
  ∀s,next≤s ∧ s<n → Znth s new_arrivals 0=Znth s old_arrivals 0

theorem repair_prefix_iff (n:Int) (od oa nd na latest:List Int) (edge next:Int) :
    ArrivalRepairProgress n od oa nd na latest edge next ↔ RepairPrefix n od oa nd na latest edge next := by
  unfold ArrivalRepairProgress RepairPrefix
  simp only [forall2_range_indexed]

def RepairOutcome (n:Int) (old_dist old_arrivals new_dist new_arrivals latest:List Int) (edge:Int) : Prop :=
  ∃stop,(edge+1≤stop ∧ stop≤n) ∧
  (∀e,0≤e ∧ e<n-1 → Znth e new_dist 0=if e=edge then Znth e old_dist 0-1 else Znth e old_dist 0) ∧
  (∀s,0≤s ∧ s<edge+1 → Znth s new_arrivals 0=Znth s old_arrivals 0) ∧
  (∀s,edge+1≤s ∧ s<stop → Znth s new_arrivals 0=Znth s old_arrivals 0-1 ∧ Znth s latest 0≤Znth s new_arrivals 0) ∧
  ((stop=n ∧ ∀s,edge+1≤s ∧ s<n → Znth s new_arrivals 0=Znth s old_arrivals 0-1) ∨
  (stop<n ∧ Znth stop new_arrivals 0=Znth stop old_arrivals 0-1 ∧
    Znth stop new_arrivals 0<Znth stop latest 0 ∧ ∀s,stop+1≤s ∧ s<n → Znth s new_arrivals 0=Znth s old_arrivals 0))

theorem repair_outcome_iff (n:Int) (od oa nd na latest:List Int) (edge:Int) :
    ArrivalRepairOutcome n od oa nd na latest edge ↔ RepairOutcome n od oa nd na latest edge := by
  unfold ArrivalRepairOutcome RepairOutcome
  simp only [forall2_range_indexed]

theorem repair_initial {n edge:Int} {dist arrivals latest:List Int}
    (hl:Zlength dist=n-1) (he:0≤edge ∧ edge<n-1) :
    ArrivalRepairProgress n dist arrivals (replace_Znth edge (Znth edge dist 0-1) dist) arrivals latest edge (edge+1) := by
  apply (repair_prefix_iff ..).mpr
  refine ⟨?_,fun s hs => rfl,?_,fun s hs => rfl⟩
  · intro e hh
    by_cases heq:e=edge
    · subst e
      rw [Znth_replace_Znth_Same 0 dist edge _ (by omega),if_pos rfl]
    · rw [Znth_replace_Znth_Diff 0 dist edge e _ (by omega) (by omega) (Ne.symm heq),if_neg heq]
  · intro s hs; omega

theorem repair_step {n edge next:Int} {od oa nd na latest:List Int}
    (he:0≤edge ∧ edge+1≤next) (hn:next<n) (hl:Zlength na=n)
    (hp:ArrivalRepairProgress n od oa nd na latest edge next)
    (hb:Znth next latest 0≤Znth next na 0-1) :
    ArrivalRepairProgress n od oa nd (replace_Znth next (Znth next na 0-1) na) latest edge (next+1) := by
  have h:=(repair_prefix_iff ..).mp hp
  have hsame:=Znth_replace_Znth_Same 0 na next (Znth next na 0-1) (by omega)
  have hdiff:∀s,0≤s ∧ s<n → s≠next →
      Znth s (replace_Znth next (Znth next na 0-1) na) 0=Znth s na 0 := by
    intro s hs hne
    exact Znth_replace_Znth_Diff 0 na next s _ (by omega) (by omega) (Ne.symm hne)
  apply (repair_prefix_iff ..).mpr
  refine ⟨h.1,?_,?_,?_⟩
  · intro s hs
    rw [hdiff s ⟨hs.1,by omega⟩ (by omega)]
    exact h.2.1 s hs
  · intro s hs
    by_cases heq:s=next
    · subst s
      rw [hsame]
      exact ⟨by rw [h.2.2.2 next ⟨by omega,hn⟩],hb⟩
    · rw [hdiff s ⟨by omega,by omega⟩ heq]
      exact h.2.2.1 s ⟨hs.1,by omega⟩
  · intro s hs
    rw [hdiff s ⟨by omega,hs.2⟩ (by omega)]
    exact h.2.2.2 s ⟨by omega,hs.2⟩
end
end SightseeingBus
