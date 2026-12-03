import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_extension
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace CF00P082
open AUXLib
open scoped BigOperators
noncomputable section
open Classical

theorem int_card_core (size runs : Int) :
    ((CoreFinset size runs).card : Int) = P082ExactCoreCount size runs := by
  unfold CoreFinset P082ExactCoreCount
  rw [Set.ncard_eq_toFinset_card _ (core_finite size runs)]

theorem extension_fibers_disjoint (size runs : Int) :
    (↑(Finset.Icc 0 (size-1)) : Set Int).PairwiseDisjoint
      (fun total => (CoreFinset total (runs-1)).image (fun pre => pre ++ [size-total])) := by
  intro a _ b _ hab
  apply Finset.disjoint_left.mpr
  intro parts ha hb
  rcases Finset.mem_image.mp ha with ⟨pa, _, hea⟩
  rcases Finset.mem_image.mp hb with ⟨pb, _, heb⟩
  have he : pa ++ [size-a] = pb ++ [size-b] := hea.trans heb.symm
  have hl : [size-a] = [size-b] := List.append_inj_right' he rfl
  have hv : size-a = size-b := (List.cons.inj hl).1
  exact hab (by omega)

theorem card_extension (size runs : Int) :
    (ExtensionFinset size runs).card =
      ∑ total ∈ Finset.Icc 0 (size-1), (CoreFinset total (runs-1)).card := by
  unfold ExtensionFinset
  rw [Finset.card_biUnion (extension_fibers_disjoint size runs)]
  apply Finset.sum_congr rfl
  intro total _
  exact Finset.card_image_of_injective _ (List.append_left_injective [size-total])

theorem card_forbidden (size runs : Int) :
    (ForbiddenFinset size runs).card = (CoreFinset (size-2) (runs-1)).card :=
  Finset.card_image_of_injective _ (List.append_left_injective [2])

theorem exact_recurrence_finset {size runs : Int} (hr : 2 ≤ runs) :
    P082ExactCoreCount size runs + P082ExactCoreCount (size-2) (runs-1) =
      ∑ total ∈ Finset.Icc 0 (size-1), P082ExactCoreCount total (runs-1) := by
  have hc := congrArg Finset.card (extension_partition (size:=size) hr)
  rw [card_extension, Finset.card_union_of_disjoint (extension_disjoint hr), card_forbidden] at hc
  have hh := congrArg (fun q : Nat => (q : Int)) hc
  simp only [Nat.cast_sum, Nat.cast_add, int_card_core] at hh
  exact hh.symm

theorem list_sum_range (n : Nat) (f : Nat → Int) :
    ((List.range n).map f).sum = ∑ q ∈ Finset.range n, f q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

theorem sum_range_finset (lo hi : Int) (f : Int → Int) :
    P082SumRange lo hi f = ∑ q ∈ Finset.Icc lo hi, f q := by
  unfold P082SumRange
  change (((List.range (hi+1-lo).toNat).flatMap (fun q : Nat => [(q : Int)])).map
    (fun q : Int => f (lo+q))).sum = _
  rw [←List.map_eq_flatMap, List.map_map, Int.Icc_eq_finset_map, Finset.sum_map]
  change ((List.range (hi+1-lo).toNat).map (fun q : Nat => f (lo+(q : Int)))).sum =
    ∑ q ∈ Finset.range (hi+1-lo).toNat, f (lo+(q : Int))
  exact list_sum_range _ _

theorem exact_recurrence {size runs : Int} (hr : 2 ≤ runs) :
    P082ExactCoreCount size runs = P082SumRange 0 (size-1) (fun total => P082ExactCoreCount total (runs-1)) -
      P082ExactCoreCount (size-2) (runs-1) := by
  rw [sum_range_finset]
  have h := exact_recurrence_finset (size:=size) hr
  omega

theorem exact_too_many {size runs : Int} (h : size < runs) : P082ExactCoreCount size runs = 0 := by
  have he : {parts | P082CoreComposition size runs parts} = (∅ : Set (List Int)) := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro parts hp
    have := core_size_ge_runs hp
    omega
  unfold P082ExactCoreCount
  rw [he, Set.ncard_empty]
  rfl

theorem exact_recurrence_c {size runs cap : Int} (hr : 2 ≤ runs) (hc : runs ≤ cap) :
    P082ExactCoreCount size runs = P082PrefixCoreCount (size-1) (runs-1) cap -
      (if 3 ≤ size then P082ExactCoreCount (size-2) (runs-1) else 0) := by
  rw [exact_recurrence hr]
  unfold P082PrefixCoreCount
  have hcap : runs-1 < cap := by omega
  simp only [hcap, ite_true]
  by_cases hs : 3 ≤ size
  · rw [if_pos hs]
  · rw [if_neg hs, exact_too_many (show size-2 < runs-1 by omega)]

end
end CF00P082
