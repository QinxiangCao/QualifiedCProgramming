import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_sums
import SumLib.ZRect
namespace SightseeingBus
open AUXLib SumLib MaxMinLib
noncomputable section

theorem fold_single_indicator (xs:List Int) (v:Int) (h:xs.Nodup) :
    xs.foldr (fun x total => (if x=v then 1 else 0)+total) (0:Int) = (if v∈xs then 1 else 0) := by
  induction xs with
  | nil => simp only [List.foldr_nil,List.not_mem_nil,ite_false]
  | cons x xs ih =>
    have hn:=List.nodup_cons.mp h
    rw [List.foldr_cons,ih hn.2]
    by_cases he:v=x
    · subst v
      rw [if_pos rfl,if_neg hn.1,if_pos (List.mem_cons_self ..)]
      rfl
    · rw [if_neg (Ne.symm he),Int.zero_add]
      simp only [List.mem_cons,he,false_or]

theorem single_indicator (lo hi v:Int) :
    SumLib.sum (fun x:Int => lo≤x ∧ x<hi) (fun x => if x=v then 1 else 0)=
      (if lo≤v ∧ v<hi then 1 else 0) := by
  rw [sum_range_unfold,fold_single_indicator _ v (NoDup_Zrange lo hi)]
  by_cases hv:lo≤v ∧ v<hi
  · rw [if_pos ((In_Zrange lo hi v).mp hv),if_pos hv]
  · rw [if_neg (fun h => hv ((In_Zrange lo hi v).mpr h)),if_neg hv]

theorem counts_interval_value {n m:Int} {destinations counts:List Int}
    (hc:DestinationCounts n m destinations counts) (lo hi:Int) (hlo:0≤lo) (hhi:hi≤n) :
    SumLib.sum (fun s:Int => lo≤s ∧ s<hi) (fun s => Znth s counts 0)=
      SumLib.sum (fun p:Int => 0≤p ∧ p<m)
        (fun p => if lo≤Znth p destinations 0-1 ∧ Znth p destinations 0-1<hi then 1 else 0) := by
  have hsum:SumLib.sum (fun s:Int => lo≤s ∧ s<hi) (fun s => Znth s counts 0)=
      SumLib.sum (fun s:Int => lo≤s ∧ s<hi)
        (fun s => SumLib.sum (fun p:Int => 0≤p ∧ p<m) (fun p => if s=Znth p destinations 0-1 then 1 else 0)) := by
    apply sum_Z_range_ext
    intro s hs
    rw [hc.2 s ⟨by omega,by omega⟩,subset_indicator]
    apply sum_Z_range_ext
    intro p hp
    have he:(Znth p destinations 0=s+1) ↔ s=Znth p destinations 0-1 := by omega
    by_cases hh:Znth p destinations 0=s+1
    · rw [if_pos hh,if_pos (he.mp hh)]
    · rw [if_neg hh,if_neg (fun h => hh (he.mpr h))]
  rw [hsum,sum_Z_rect_swap]
  apply sum_Z_range_ext
  intro p hp
  exact single_indicator lo hi (Znth p destinations 0-1)

theorem counts_interval_bounds {n m:Int} {destinations counts:List Int}
    (hc:DestinationCounts n m destinations counts) (hm:0≤m)
    (lo hi:Int) (hlo:0≤lo) (hhi:hi≤n) :
    0≤SumLib.sum (fun s:Int => lo≤s ∧ s<hi) (fun s => Znth s counts 0) ∧
      SumLib.sum (fun s:Int => lo≤s ∧ s<hi) (fun s => Znth s counts 0)≤m := by
  rw [counts_interval_value hc lo hi hlo hhi]
  have hb:=sum_Z_range_bounds 0 m
    (fun p => if lo≤Znth p destinations 0-1 ∧ Znth p destinations 0-1<hi then 1 else 0) 0 1 hm
    (by intro p hp
        change 0≤(if lo≤Znth p destinations 0-1 ∧ Znth p destinations 0-1<hi then 1 else 0) ∧
          (if lo≤Znth p destinations 0-1 ∧ Znth p destinations 0-1<hi then 1 else 0)≤1
        split_ifs <;> omega)
  simpa only [Int.sub_zero,Int.mul_zero,Int.mul_one] using hb
end
end SightseeingBus
