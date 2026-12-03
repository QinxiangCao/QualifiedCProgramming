import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_lib
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Finite.Prod

namespace CF00P082
open AUXLib

theorem bounded_lists_finite (n : Nat) (s : Set Int) (hs : s.Finite) :
    {xs : List Int | xs.length = n ∧ ∀ x ∈ xs, x ∈ s}.Finite := by
  induction n with
  | zero =>
    apply (Set.finite_singleton ([] : List Int)).subset
    intro xs hx
    have he : xs = [] := List.length_eq_zero_iff.mp hx.1
    exact he
  | succ n ih =>
    apply ((hs.prod ih).image (fun p : Int × List Int => p.1 :: p.2)).subset
    intro xs hx
    cases xs with
    | nil =>
      have hl := hx.1
      change 0 = n+1 at hl
      omega
    | cons x rest =>
      refine ⟨(x, rest), ?_, rfl⟩
      refine ⟨hx.2 x (List.mem_cons_self), ?_⟩
      exact ⟨by simpa only [List.length_cons, Nat.add_right_cancel_iff] using hx.1,
        fun y hy => hx.2 y (List.mem_cons_of_mem x hy)⟩

theorem int_bounded_lists_finite (n lo hi : Int) :
    {xs : List Int | Zlength xs = n ∧ Forall (fun x => lo ≤ x ∧ x ≤ hi) xs}.Finite := by
  apply (bounded_lists_finite n.toNat (Set.Icc lo hi) (Set.finite_Icc lo hi)).subset
  intro xs hx
  have hn : (xs.length : Int) = n := hx.1
  refine ⟨by omega, ?_⟩
  intro x hxmem
  exact Forall.iff_forall_mem.mp hx.2 x hxmem

theorem core_finite (size runs : Int) : {parts | P082CoreComposition size runs parts}.Finite := by
  apply (int_bounded_lists_finite runs 1 size).subset
  intro parts hp
  refine ⟨hp.1.1, Forall.iff_forall_mem.mpr ?_⟩
  intro x hx
  have h := Forall.iff_forall_mem.mp hp.1.2 x hx
  omega

theorem output_carrier_finite (n k : Int) :
    {b : List Int | (Zlength b = n ∧ Forall (fun d => 0 ≤ d ∧ d < n) b) ∧
      ∃ a, Zlength a = n ∧ UsesEveryValue k a ∧ DistanceArray a b}.Finite := by
  apply (int_bounded_lists_finite n 0 (n-1)).subset
  intro b hb
  refine ⟨hb.1.1, Forall.iff_forall_mem.mpr ?_⟩
  intro x hx
  have h := Forall.iff_forall_mem.mp hb.1.2 x hx
  omega

end CF00P082
