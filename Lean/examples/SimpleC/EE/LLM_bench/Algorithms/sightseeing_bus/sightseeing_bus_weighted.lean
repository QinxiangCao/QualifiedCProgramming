import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_counts
namespace SightseeingBus
open AUXLib SumLib MaxMinLib
noncomputable section

def ChainWeightedArrivalTotal (n:Int) (counts arrivals:List Int) (total:Int) : Prop :=
  total=SumLib.sum (fun s:Int => 1≤s ∧ s<n) (fun s => Znth s counts 0*Znth s arrivals 0)

theorem fold_weighted_indicator (xs:List Int) (v:Int) (f:Int → Int) (h:xs.Nodup) :
    xs.foldr (fun x total => (if x=v then f x else 0)+total) (0:Int) = (if v∈xs then f v else 0) := by
  induction xs with
  | nil => simp only [List.foldr_nil,List.not_mem_nil,ite_false]
  | cons x xs ih =>
    have hn:=List.nodup_cons.mp h
    rw [List.foldr_cons,ih hn.2]
    by_cases he:v=x
    · subst v
      rw [if_pos rfl,if_neg hn.1,if_pos (List.mem_cons_self ..),Int.add_zero]
    · rw [if_neg (Ne.symm he),Int.zero_add]
      simp only [List.mem_cons,he,false_or]

theorem weighted_indicator (lo hi v:Int) (f:Int → Int) :
    SumLib.sum (fun s:Int => lo≤s ∧ s<hi) (fun s => if s=v then f s else 0)=
      (if lo≤v ∧ v<hi then f v else 0) := by
  rw [sum_range_unfold,fold_weighted_indicator _ v f (NoDup_Zrange lo hi)]
  by_cases hv:lo≤v ∧ v<hi
  · rw [if_pos ((In_Zrange lo hi v).mp hv),if_pos hv]
  · rw [if_neg (fun h => hv ((In_Zrange lo hi v).mpr h)),if_neg hv]

theorem weighted_by_passengers {n m:Int} {destinations counts arrivals:List Int}
    (hc:DestinationCounts n m destinations counts)
    (hd:∀p,0≤p ∧ p<m → 2≤Znth p destinations 0 ∧ Znth p destinations 0≤n) :
    SumLib.sum (fun s:Int => 1≤s ∧ s<n) (fun s => Znth s counts 0*Znth s arrivals 0)=
      SumLib.sum (fun p:Int => 0≤p ∧ p<m) (fun p => Znth (Znth p destinations 0-1) arrivals 0) := by
  have he:SumLib.sum (fun s:Int => 1≤s ∧ s<n) (fun s => Znth s counts 0*Znth s arrivals 0)=
      SumLib.sum (fun s:Int => 1≤s ∧ s<n)
        (fun s => SumLib.sum (fun p:Int => 0≤p ∧ p<m)
          (fun p => if s=Znth p destinations 0-1 then Znth s arrivals 0 else 0)) := by
    apply sum_Z_range_ext
    intro s hs
    rw [hc.2 s ⟨by omega,hs.2⟩,subset_indicator,←SumLib.sum_factor_r]
    apply sum_Z_range_ext
    intro p hp
    by_cases hh:Znth p destinations 0=s+1
    · rw [if_pos hh,if_pos (by omega),Int.one_mul]
    · rw [if_neg hh,if_neg (by omega),Int.zero_mul]
  rw [he,sum_Z_rect_swap]
  apply sum_Z_range_ext
  intro p hp
  rw [weighted_indicator 1 n (Znth p destinations 0-1)]
  have hb:=hd p hp
  rw [if_pos (by omega)]

theorem passenger_weighted {n m total:Int} {times destinations counts arrivals:List Int}
    (hc:DestinationCounts n m destinations counts)
    (hd:∀p,0≤p ∧ p<m → 2≤Znth p destinations 0 ∧ Znth p destinations 0≤n)
    (ht:PassengerTravelTotal m times destinations arrivals total) :
    total=SumLib.sum (fun s:Int => 1≤s ∧ s<n) (fun s => Znth s counts 0*Znth s arrivals 0)-
      SumLib.sum (fun p:Int => 0≤p ∧ p<m) (fun p => Znth p times 0) := by
  unfold PassengerTravelTotal at ht
  rw [SumLib.sum_sub,←weighted_by_passengers hc hd] at ht
  exact ht
end
end SightseeingBus
