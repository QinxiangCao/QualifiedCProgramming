import SimpleC.SL.LeanPrinterPrelude
import AUXLib.ListLib.Arithmetic
import SumLib.ZRange
import MaxMinLib.Interface
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P002_1747A_two_groups_lib
open AUXLib MaxMinLib

noncomputable def TwoGroupValue (a : List Int) (first : Int → Prop) (value : Int) : Prop :=
  value = Z.abs (SumLib.sum (fun i : Int => (0 ≤ i ∧ i < Zlength a) ∧ first i) (fun i => Znth i a 0)) -
    Z.abs (SumLib.sum (fun i : Int => (0 ≤ i ∧ i < Zlength a) ∧ ¬first i) (fun i => Znth i a 0))
def Pre (a : List Int) : Prop := (1 ≤ Zlength a ∧ Zlength a ≤ 100000) ∧ ∀ x ∈ a, -1000000000 ≤ x ∧ x ≤ 1000000000
noncomputable def Spec (a : List Int) (out : Int) : Prop :=
  max_value_of_subset (· ≤ ·) (fun candidate : (Int → Prop) × Int => TwoGroupValue a candidate.1 candidate.2) Prod.snd out

theorem partition_indexed_sum__final_result (low high : Int) (first : Int → Prop) (f : Int → Int) :
    SumLib.sum (fun i => (low ≤ i ∧ i < high) ∧ first i) f +
      SumLib.sum (fun i => (low ≤ i ∧ i < high) ∧ ¬first i) f =
      SumLib.sum (fun i => low ≤ i ∧ i < high) f := by
  classical
  simp only [SumLib.sum,SumLib.enum,SumLib.finite_Z_range',SumLib.finite_Z_range]
  generalize SumLib.Zrange low high = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : first x
    · simp only [List.filter_cons, h, decide_true, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,List.foldr_cons] at *
      omega
    · simp only [List.filter_cons, h, decide_false, not_false_eq_true, decide_true, Bool.false_eq_true, ↓reduceIte,List.foldr_cons] at *
      omega

theorem indexed_sum_all__final_result (low high : Int) (f : Int → Int) :
    SumLib.sum (fun i => (low ≤ i ∧ i < high) ∧ True) f = SumLib.sum (fun i => low ≤ i ∧ i < high) f := by
  simp only [SumLib.sum,SumLib.enum,SumLib.finite_Z_range',SumLib.finite_Z_range,decide_true,List.filter_true]

theorem indexed_sum_none__final_result (low high : Int) (f : Int → Int) :
    SumLib.sum (fun i => (low ≤ i ∧ i < high) ∧ ¬True) f = 0 := by
  simp only [SumLib.sum,SumLib.enum,SumLib.finite_Z_range',not_true_eq_false,decide_false,List.filter_false,List.foldr_nil]

theorem two_group_value_upper_bound__final_result (a : List Int) (first : Int → Prop) (value : Int)
    (hv : TwoGroupValue a first value) : value ≤ Z.abs (AUXLib.sum a) := by
  have hp := partition_indexed_sum__final_result 0 (Zlength a) first (fun i => Znth i a 0)
  rw [← SumLib.list_sum_as_Z_range_sum] at hp
  unfold TwoGroupValue at hv
  simp only [Z.abs,Int.ofNat_eq_coe] at hv ⊢
  let y := SumLib.sum (fun i : Int => (0 ≤ i ∧ i < Zlength a) ∧ ¬first i) (fun i => Znth i a 0)
  have ht := Int.natAbs_add_le (AUXLib.sum a) (-y)
  rw [Int.natAbs_neg] at ht
  have he : AUXLib.sum a + -y = SumLib.sum (fun i : Int => (0 ≤ i ∧ i < Zlength a) ∧ first i) (fun i => Znth i a 0) := by dsimp only [y]; omega
  rw [he] at ht
  dsimp only [y] at ht
  omega

theorem spec_abs_total__final_result (a : List Int) : Spec a (Z.abs (AUXLib.sum a)) := by
  refine ⟨((fun _ => True),Z.abs (AUXLib.sum a)),⟨?_,?_⟩,rfl⟩
  · change TwoGroupValue a (fun _ => True) (Z.abs (AUXLib.sum a))
    unfold TwoGroupValue
    rw [indexed_sum_all__final_result,indexed_sum_none__final_result,← SumLib.list_sum_as_Z_range_sum]
    rfl
  · rintro ⟨first,value⟩ hv
    exact two_group_value_upper_bound__final_result a first value hv

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P002_1747A_two_groups_lib
