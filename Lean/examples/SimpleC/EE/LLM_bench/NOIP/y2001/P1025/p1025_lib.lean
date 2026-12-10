import SimpleC.SL.LeanPrinterPrelude
import SumLib.ZRange
import Mathlib.Data.List.Nodup

namespace SimpleC.EE.LLM_bench.NOIP.y2001.P1025.p1025_lib
open AUXLib
noncomputable section

-- The actual FiniteExtra dependencies of PartitionCount, kept case-local.
-- This preserves the source enumeration order, including the negative-length branch.
def all_lists {A : Type u} : Nat → List A → List (List A)
  | 0, _ => [[]]
  | k+1, alphabet => alphabet.flatMap (fun x => (all_lists k alphabet).map (List.cons x))

theorem in_all_lists {A : Type u} (alphabet : List A) (k : Nat) (xs : List A) :
    xs ∈ all_lists k alphabet ↔ xs.length = k ∧ ∀ x ∈ xs, x ∈ alphabet := by
  induction k generalizing xs with
  | zero =>
    simp only [all_lists, List.mem_singleton]
    constructor
    · rintro rfl
      simp
    · intro h
      exact List.length_eq_zero_iff.mp h.1
  | succ k ih =>
    cases xs with
    | nil => simp [all_lists]
    | cons x xs =>
      simp only [all_lists, List.mem_flatMap, List.mem_map]
      constructor
      · rintro ⟨y, hy, ys, hys, heq⟩
        cases heq
        obtain ⟨hl, ha⟩ := (ih xs).mp hys
        exact ⟨by simp [hl], by simpa using And.intro hy ha⟩
      · intro h
        refine ⟨x, h.2 x (by simp), xs, ?_, rfl⟩
        apply (ih xs).mpr
        exact ⟨by simpa using h.1, fun y hy => h.2 y (by simp [hy])⟩

theorem NoDup_all_lists {A : Type u} (alphabet : List A) (k : Nat)
    (h : alphabet.Nodup) : (all_lists k alphabet).Nodup := by
  induction k with
  | zero => simp [all_lists]
  | succ k ih =>
    apply List.nodup_flatMap.mpr
    refine ⟨fun x _ => ih.map (by intro a b he; exact List.cons.inj he |>.2), ?_⟩
    apply h.imp
    intro x y hxy
    apply List.disjoint_left.mpr
    intro zs hx hy
    obtain ⟨xs, _, hx⟩ := List.mem_map.mp hx
    obtain ⟨ys, _, hy⟩ := List.mem_map.mp hy
    exact hxy (List.cons.inj (hx.trans hy.symm)).1

noncomputable def Finite_subset {A : Type u} (P Q : A → Prop) [h : SumLib.Finite P] :
    SumLib.Finite (fun x => P x ∧ Q x) := by
  classical
  refine ⟨h.enum.filter (fun x => decide (Q x)), ?_, h.enum_nodup.filter _⟩
  intro x
  simp only [List.mem_filter, decide_eq_true_eq, ← h.enum_ok]

noncomputable def Finite_bounded_lists {A : Type u} (n : Int) (Alpha : A → Prop)
    [h : SumLib.Finite Alpha] : SumLib.Finite (fun xs : List A => Zlength xs = n ∧ Forall Alpha xs) := by
  refine ⟨if n < 0 then [] else all_lists n.toNat h.enum, ?_, ?_⟩
  · intro xs
    split_ifs with hn
    · simp only [List.not_mem_nil, iff_false]
      intro hxs
      have : (xs.length : Int) = n := hxs.1
      omega
    · rw [in_all_lists]
      constructor
      · intro hxs
        have hl : (xs.length : Int) = n := hxs.1
        refine ⟨by omega, ?_⟩
        intro x hx
        exact (h.enum_ok x).mp (Forall.iff_forall_mem.mp hxs.2 x hx)
      · intro hxs
        refine ⟨?_, Forall.iff_forall_mem.mpr ?_⟩
        · change (xs.length : Int) = n
          omega
        · intro x hx
          exact (h.enum_ok x).mpr (hxs.2 x hx)
  · split_ifs
    · exact List.nodup_nil
    · exact NoDup_all_lists h.enum n.toNat h.enum_nodup

noncomputable instance finite_partition_candidates (n k : Int) :
    SumLib.Finite (fun parts : List Int =>
      (Zlength parts = k ∧ Forall (fun x : Int => (0 ≤ x ∧ x < n+1) ∧ 1 ≤ x) parts) ∧
      increasing parts ∧ AUXLib.sum parts = n) := by
  letI : SumLib.Finite (fun x : Int => (0 ≤ x ∧ x < n+1) ∧ 1 ≤ x) :=
    SumLib.finite_Z_range' 0 (n+1) (fun x => 1 ≤ x)
  letI := Finite_bounded_lists k (fun x : Int => (0 ≤ x ∧ x < n+1) ∧ 1 ≤ x)
  exact Finite_subset _ _

noncomputable def PartitionCount (n k out : Int) : Prop :=
  out = SumLib.sum
    (fun parts : List Int =>
      (Zlength parts = k ∧ Forall (fun x : Int => (0 ≤ x ∧ x < n+1) ∧ 1 ≤ x) parts) ∧
      increasing parts ∧ AUXLib.sum parts = n) (fun _ => 1)

end
end SimpleC.EE.LLM_bench.NOIP.y2001.P1025.p1025_lib
