import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_aggregation
import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_arrays
namespace SightseeingBus
open AUXLib SumLib MaxMinLib
noncomputable section

theorem aggregation_step {n m i:Int} {times origins destinations latest counts next_latest next_counts:List Int}
    (hi:0≤i ∧ i<m) (h:PassengerAggregationPrefix n m times origins destinations i latest counts)
    (hl:∀s,0≤s ∧ s<n → Znth s next_latest 0=
      if Znth i origins 0=s+1 then max (Znth s latest 0) (Znth i times 0) else Znth s latest 0)
    (hc:∀s,0≤s ∧ s<n → Znth s next_counts 0=Znth s counts 0+(if Znth i destinations 0=s+1 then 1 else 0)) :
    PassengerAggregationPrefix n m times origins destinations (i+1) next_latest next_counts := by
  constructor
  · intro s hs
    rw [hl s hs]
    exact latest_prefix_step hi (h.1 s hs)
  · intro s hs
    rw [hc s hs,filter_extend i _ _ hi.1,←h.2 s hs]
    simp only [hi.2,true_and]

theorem increment_counts {n:Int} {counts:List Int} (hl:Zlength counts=n) (dst:Int) (hd:1≤dst ∧ dst≤n) :
    ∀s,0≤s ∧ s<n → Znth s (replace_Znth (dst-1) (Znth (dst-1) counts 0+1) counts) 0=
      Znth s counts 0+(if dst=s+1 then 1 else 0) := by
  intro s hs
  by_cases he:s=dst-1
  · subst s
    rw [Znth_replace_Znth_Same 0 counts (dst-1) _ (by omega),if_pos (by omega)]
  · rw [Znth_replace_Znth_Diff 0 counts (dst-1) s _ (by omega) (by omega) (Ne.symm he),if_neg (by omega),Int.add_zero]

theorem update_latest {n:Int} {latest:List Int} (hl:Zlength latest=n) (origin time:Int)
    (ho:1≤origin ∧ origin≤n) : ∀s,0≤s ∧ s<n →
    Znth s (replace_Znth (origin-1) (max (Znth (origin-1) latest 0) time) latest) 0=
      if origin=s+1 then max (Znth s latest 0) time else Znth s latest 0 := by
  intro s hs
  by_cases he:s=origin-1
  · subst s
    rw [Znth_replace_Znth_Same 0 latest (origin-1) _ (by omega),if_pos (by omega)]
  · rw [Znth_replace_Znth_Diff 0 latest (origin-1) s _ (by omega) (by omega) (Ne.symm he),if_neg (by omega)]

theorem latest_unchanged {latest:List Int} {origin time:Int} (h:time≤Znth (origin-1) latest 0) :
    ∀s,Znth s latest 0=(if origin=s+1 then max (Znth s latest 0) time else Znth s latest 0) := by
  intro s
  by_cases he:origin=s+1
  · rw [if_pos he]
    have hs:s=origin-1 := by omega
    rw [hs,max_eq_left h]
  · rw [if_neg he]
end
end SightseeingBus
