import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_finite

namespace CF00P082
open AUXLib
noncomputable section
open Classical

theorem core_one_iff {size : Int} {parts : List Int} :
    P082CoreComposition size 1 parts ↔ 1 ≤ size ∧ parts = [size] := by
  constructor
  · intro h
    have hl : parts.length = 1 := by have := h.1.1; change (parts.length : Int) = 1 at this; omega
    rcases List.length_eq_one_iff.mp hl with ⟨x, rfl⟩
    have he : x = size := by simpa only [List.foldr_cons, List.foldr_nil, add_zero] using h.2.1
    subst x
    have hb := Forall.iff_forall_mem.mp h.1.2 size (List.mem_cons_self)
    exact ⟨hb.1, rfl⟩
  · rintro ⟨hsize, rfl⟩
    refine ⟨⟨by rfl, Forall.iff_forall_mem.mpr ?_⟩, by simp only [List.foldr_cons, List.foldr_nil, add_zero], ?_⟩
    · intro x hx
      have he : x = size := List.mem_singleton.mp hx
      subst x; omega
    · intro t ht; omega

theorem exact_one_positive {size : Int} (hs : 1 ≤ size) : P082ExactCoreCount size 1 = 1 := by
  have he : {parts | P082CoreComposition size 1 parts} = ({[size]} : Set (List Int)) := by
    ext parts
    change P082CoreComposition size 1 parts ↔ parts = [size]
    rw [core_one_iff]; exact and_iff_right hs
  unfold P082ExactCoreCount
  rw [he, Set.ncard_singleton]
  rfl

theorem core_zero_absent {runs : Int} (hr : 1 ≤ runs) :
    {parts | P082CoreComposition 0 runs parts} = (∅ : Set (List Int)) := by
  apply Set.eq_empty_iff_forall_not_mem.mpr
  intro parts h
  have he : parts = [] := by
    cases parts with
    | nil => rfl
    | cons x xs =>
      have hb := Forall.iff_forall_mem.mp h.1.2 x (List.mem_cons_self)
      omega
  rw [he] at h
  have hl := h.1.1
  change 0 = runs at hl
  omega

theorem exact_zero {runs : Int} (hr : 1 ≤ runs) : P082ExactCoreCount 0 runs = 0 := by
  unfold P082ExactCoreCount
  rw [core_zero_absent hr, Set.ncard_empty]
  rfl

theorem sum_range_empty {lo hi : Int} (hh : hi < lo) (f : Int → Int) : P082SumRange lo hi f = 0 := by
  unfold P082SumRange
  have he : (hi+1-lo).toNat = 0 := by omega
  rw [he]; rfl

theorem saturated_zero {threshold : Int} (ht : 1 ≤ threshold) :
    P082SaturatedCoreCount 0 threshold = 0 :=
  sum_range_empty (by omega) _

theorem prefix_zero {threshold cap : Int} (ht : 1 ≤ threshold) :
    P082PrefixCoreCount 0 threshold cap = 0 := by
  unfold P082PrefixCoreCount P082SumRange
  change (if threshold < cap then P082ExactCoreCount 0 threshold else P082SaturatedCoreCount 0 threshold) + 0 = 0
  rw [exact_zero ht, saturated_zero ht]
  split <;> rfl

theorem sum_range_succ {lo hi : Int} (hh : lo ≤ hi+1) (f : Int → Int) :
    P082SumRange lo (hi+1) f = P082SumRange lo hi f + f (hi+1) := by
  unfold P082SumRange
  have he : (hi+1+1-lo).toNat = (hi+1-lo).toNat+1 := by omega
  rw [he, List.range_succ]
  change (((List.range (hi+1-lo).toNat ++ [(hi+1-lo).toNat]).flatMap
    (fun a : Nat => [(a : Int)])).map (fun a : Int => f (lo+a))).sum =
    (((List.range (hi+1-lo).toNat).flatMap (fun a : Nat => [(a : Int)])).map
      (fun a : Int => f (lo+a))).sum + f (hi+1)
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [List.map_append, List.sum_append]
  have hv : lo + ((hi+1-lo).toNat : Int) = hi+1 := by omega
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv, add_zero]

theorem prefix_one {size cap : Int} (hs : 0 ≤ size) (hc : 2 ≤ cap) :
    P082PrefixCoreCount size 1 cap = size := by
  have hh : ∀ t : Nat, P082PrefixCoreCount (t : Int) 1 cap = (t : Int) := by
    intro t
    induction t with
    | zero => exact prefix_zero (by omega)
    | succ t ih =>
      unfold P082PrefixCoreCount at ih ⊢
      have hc' : (1 : Int) < cap := by omega
      simp only [hc', ite_true] at ih ⊢
      change P082SumRange 0 ((t : Int)+1) (fun total => P082ExactCoreCount total 1) = (t : Int)+1
      rw [sum_range_succ (by omega), ih, exact_one_positive (by omega)]
  simpa only [Int.toNat_of_nonneg hs] using hh size.toNat

theorem semantic_one_value {k row : Int} (hk : 2 ≤ k) (hr : 1 ≤ row)
    (hmod : row < P082Modulus) :
    P082Norm (if (1 : Int) < k then P082ExactCoreCount row 1 else P082SaturatedCoreCount row k) = 1 ∧
      P082Norm (P082PrefixCoreCount row 1 k) = row := by
  have hk' : (1 : Int) < k := by omega
  rw [if_pos hk', exact_one_positive hr, prefix_one (by omega) hk]
  exact ⟨by rfl, Int.emod_eq_of_lt (by omega) hmod⟩

theorem semantic_zero {k col : Int} {dp pref : List Int} (hk : 1 ≤ k) (hc : 1 ≤ col)
    (hd : Znth (P082Index k 0 col) dp 0 = 0)
    (hp : Znth (P082Index k 0 col) pref 0 = 0) : P082SemanticCell k 0 col dp pref := by
  unfold P082SemanticCell
  rw [hd, hp, exact_zero hc, saturated_zero hk, prefix_zero hc]
  unfold P082Norm
  split <;> simp only [Int.zero_emod, and_self]

end
end CF00P082
