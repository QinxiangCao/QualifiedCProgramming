import SimpleC.SL.LeanPrinterPrelude
import SumLib.ZRange
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P024_1102C_doors_breaking_and_repairing_lib
open AUXLib
noncomputable local instance (P : Prop) : Decidable P := Classical.propDecidable P

-- Cardinality is the finite sum of the constant one, as in Rocq's set_card.
noncomputable def WeakDoorCount (x : Int) (a : List Int) : Int :=
  SumLib.sum (fun i : Int => (0≤i ∧ i<Zlength a) ∧ Znth i a 0≤x) (fun _ => 1)
def Pre (_x _y : Int) (_a : List Int) : Prop := True
noncomputable def Spec (x y : Int) (a : List Int) (out : Int) : Prop :=
  out = if y<x then Zlength a else (WeakDoorCount x a+1)/2

theorem count_as_sum (low high : Int) (P : Int → Prop) :
    SumLib.sum (fun i => (low≤i ∧ i<high) ∧ P i) (fun _ => 1) =
    SumLib.sum (fun i => low≤i ∧ i<high) (fun i => if P i then 1 else 0) := by
  classical
  simp only [SumLib.sum,SumLib.enum,SumLib.finite_Z_range',SumLib.finite_Z_range]
  generalize SumLib.Zrange low high=xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : P x
    · simp only [List.filter_cons,h,decide_true,↓reduceIte,List.foldr_cons,ih]
    · simp only [List.filter_cons,h,decide_false,Bool.false_eq_true,↓reduceIte,List.foldr_cons,ih,Int.zero_add]

theorem weak_door_count_prefix (x : Int) (a : List Int) (i : Int)
    (hi : 0≤i ∧ i≤Zlength a) :
    WeakDoorCount x (sublist 0 i a)=
    SumLib.sum (fun j : Int => 0≤j ∧ j<i) (fun j : Int => if Znth j a 0≤x then 1 else 0) := by
  classical
  unfold WeakDoorCount
  rw [count_as_sum]
  have hl : Zlength (sublist 0 i a)=i := ListLib.Zlength_sublist0 i a hi
  rw [hl]
  apply SumLib.sum_Z_range_ext
  intro j hj
  have he : Znth j (sublist 0 i a) 0=Znth j a 0 := by
    exact ListLib.Znth_sublist0 0 j i a hj
  rw [he]
  by_cases hv : Znth j a 0≤x <;> simp only [hv,↓reduceIte]

theorem weak_door_count_empty__count_transitions (x : Int) (a : List Int) :
    WeakDoorCount x (sublist 0 0 a)=0 := by
  rw [weak_door_count_prefix x a 0 ⟨by omega,Zlength_nonneg a⟩]
  exact SumLib.sum_Z_range_empty 0 0 _ (by omega)

theorem weak_door_count_sublist_succ_le__count_transitions (x : Int) (a : List Int) (i : Int)
    (hi : 0≤i ∧ i<Zlength a) (hv : Znth i a 0≤x) :
    WeakDoorCount x (sublist 0 (i+1) a)=WeakDoorCount x (sublist 0 i a)+1 := by
  classical
  rw [weak_door_count_prefix x a (i+1) (by omega),weak_door_count_prefix x a i (by omega),
    SumLib.sum_Z_range_extend_right 0 i _ hi.1,if_pos hv]

theorem weak_door_count_sublist_succ_gt__count_transitions (x : Int) (a : List Int) (i : Int)
    (hi : 0≤i ∧ i<Zlength a) (hv : Znth i a 0>x) :
    WeakDoorCount x (sublist 0 (i+1) a)=WeakDoorCount x (sublist 0 i a) := by
  classical
  rw [weak_door_count_prefix x a (i+1) (by omega),weak_door_count_prefix x a i (by omega),
    SumLib.sum_Z_range_extend_right 0 i _ hi.1,if_neg (by omega),Int.add_zero]

theorem weak_door_count_sublist_full__return_specs (x : Int) (a : List Int) :
    WeakDoorCount x (sublist 0 (Zlength a) a)=WeakDoorCount x a := by
  rw [sublist_self a (Zlength a) rfl]
end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P024_1102C_doors_breaking_and_repairing_lib
