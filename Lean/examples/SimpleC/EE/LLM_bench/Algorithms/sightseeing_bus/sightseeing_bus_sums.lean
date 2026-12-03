import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_indexed
namespace SightseeingBus
open AUXLib SumLib MaxMinLib
noncomputable section
noncomputable local instance (P:Prop) : Decidable P := Classical.propDecidable P

theorem subset_indicator (lo hi:Int) (P:Int → Prop) (f:Int → Int) :
    SumLib.sum (fun x:Int => (lo≤x ∧ x<hi) ∧ P x) f =
      SumLib.sum (fun x:Int => lo≤x ∧ x<hi) (fun x => if P x then f x else 0) := by
  simp only [SumLib.sum,SumLib.enum,finite_Z_range',finite_Z_range]
  generalize Zrange lo hi=xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h:P x <;>
      simp only [List.filter_cons,h,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,List.foldr_cons,ih,Int.zero_add]

theorem filter_extend (hi:Int) (P:Int → Prop) (f:Int → Int) (hh:0≤hi) :
    SumLib.sum (fun x:Int => (0≤x ∧ x<hi+1) ∧ P x) f =
      SumLib.sum (fun x:Int => (0≤x ∧ x<hi) ∧ P x) f+(if P hi then f hi else 0) := by
  rw [subset_indicator,subset_indicator,sum_Z_range_extend_right 0 hi _ hh]

theorem filter_redundant (lo hi bound:Int) (P:Int → Prop) (f:Int → Int) (hb:hi≤bound) :
    SumLib.sum (fun x:Int => (lo≤x ∧ x<hi) ∧ (x<bound ∧ P x)) f =
      SumLib.sum (fun x:Int => (lo≤x ∧ x<hi) ∧ P x) f := by
  rw [subset_indicator,subset_indicator]
  apply sum_Z_range_ext
  intro x hx
  have hb':x<bound := by omega
  simp only [hb',true_and]

theorem filter_count_bounds (lo hi:Int) (P:Int → Prop) (hh:lo≤hi) :
    0≤SumLib.sum (fun x:Int => (lo≤x ∧ x<hi) ∧ P x) (fun _ => 1) ∧
      SumLib.sum (fun x:Int => (lo≤x ∧ x<hi) ∧ P x) (fun _ => 1)≤hi-lo := by
  rw [subset_indicator]
  have h:=sum_Z_range_bounds lo hi (fun x => if P x then 1 else 0) 0 1 hh
    (by intro x hx; change 0≤(if P x then 1 else 0) ∧ (if P x then 1 else 0)≤1; split_ifs <;> omega)
  simpa only [Int.zero_mul,Int.one_mul,Int.mul_zero,Int.mul_one] using h

theorem range_redundant (lo hi bound:Int) (f:Int → Int) (hb:hi≤bound) :
    SumLib.sum (fun x:Int => (lo≤x ∧ x<hi) ∧ x<bound) f =
      SumLib.sum (fun x:Int => lo≤x ∧ x<hi) f := by
  rw [subset_indicator]
  apply sum_Z_range_ext
  intro x hx
  rw [if_pos (by omega)]

theorem travel_prefix_step (m:Int) (times destinations arrivals:List Int) (i total:Int)
    (hi:0≤i ∧ i<m) (hp:TravelSumPrefix m times destinations arrivals i total) :
    TravelSumPrefix m times destinations arrivals (i+1)
      (total+Znth (Znth i destinations 0-1) arrivals 0-Znth i times 0) := by
  unfold TravelSumPrefix at *
  rw [filter_extend i (fun x => x<m) _ hi.1,if_pos hi.2,←hp]
  omega

theorem travel_prefix_done (m:Int) (times destinations arrivals:List Int) (total:Int)
    (hp:TravelSumPrefix m times destinations arrivals m total) :
    PassengerTravelTotal m times destinations arrivals total := by
  unfold TravelSumPrefix at hp
  rw [range_redundant 0 m m _ (by omega)] at hp
  exact hp
end
end SightseeingBus
