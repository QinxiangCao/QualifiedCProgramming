import SimpleC.SL.LeanPrinterPrelude
import SumLib.ZRange
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P006_867A_between_the_offices_lib
open AUXLib SumLib
-- Rocq sum_range includes its upper endpoint; use the equal half-open range here.
def TransitionCount (days : List Int) (source target : Int) : Int :=
  SumLib.sum (fun i : Int => 0 ≤ i ∧ i < Zlength days - 1)
    (fun i => if Znth i days 0 = source ∧ Znth (i+1) days 0 = target then 1 else 0)
def Pre (_ : List Int) : Prop := True
def Spec (days : List Int) (out : Bool) : Prop :=
  (out=true ∧ TransitionCount days 83 70 > TransitionCount days 70 83) ∨
  (out=false ∧ TransitionCount days 83 70 ≤ TransitionCount days 70 83)
def VerdictCode (answer : Bool) (code : Int) : Prop :=
  (answer=true ∧ code=1) ∨ (answer=false ∧ code=0)

theorem transition_pair_balance__endpoint_verdicts (x y : Int)
    (hx : x=83 ∨ x=70) (hy : y=83 ∨ y=70) :
    (if x=83 ∧ y=70 then (1:Int) else 0) - (if x=70 ∧ y=83 then 1 else 0) =
    (if x=83 then 1 else 0) - (if y=83 then 1 else 0) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

theorem endpoint_indicator_telescope__endpoint_verdicts (f : Int → Int) (high : Int) (hh : 1 ≤ high) :
    SumLib.sum (fun i => 0 ≤ i ∧ i < high) (fun i => f i - f (i+1)) = f 0-f high := by
  rw [sum_Z_range_sub, ← sum_Z_range_shift_1 0 high f]
  rw [sum_Z_range_cons 0 high f (by omega)]
  change f 0 + SumLib.sum (fun i : Int => 1 ≤ i ∧ i < high) f - SumLib.sum (fun i : Int => 1 ≤ i ∧ i < high+1) f = f 0-f high
  rw [sum_Z_range_extend_right 1 high f hh]
  omega

theorem transition_count_balance_by_endpoints__endpoint_verdicts (days : List Int)
    (hl : 2 ≤ Zlength days) (ha : ∀ i, 0 ≤ i ∧ i < Zlength days → Znth i days 0=83 ∨ Znth i days 0=70) :
    TransitionCount days 83 70 - TransitionCount days 70 83 =
    (if Znth 0 days 0=83 then 1 else 0) - (if Znth (Zlength days-1) days 0=83 then 1 else 0) := by
  unfold TransitionCount
  rw [← sum_Z_range_sub]
  calc
    _ = SumLib.sum (fun i : Int => 0 ≤ i ∧ i < Zlength days-1)
      (fun i => (if Znth i days 0=83 then 1 else 0) - (if Znth (i+1) days 0=83 then 1 else 0)) := by
        apply sum_Z_range_ext
        intro i hi
        exact transition_pair_balance__endpoint_verdicts _ _ (ha i (by omega)) (ha (i+1) (by omega))
    _ = _ := endpoint_indicator_telescope__endpoint_verdicts (fun i => if Znth i days 0=83 then 1 else 0) _ (by omega)
end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P006_867A_between_the_offices_lib
