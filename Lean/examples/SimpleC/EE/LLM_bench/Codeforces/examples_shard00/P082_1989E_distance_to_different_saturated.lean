import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_recurrence

namespace CF00P082
open AUXLib
open scoped BigOperators
noncomputable section
open Classical

theorem interval_shift (lo hi : Int) (f : Int → Int) :
    (∑ r ∈ Finset.Icc lo hi, f (r-1)) = ∑ r ∈ Finset.Icc (lo-1) (hi-1), f r := by
  apply Finset.sum_bij (fun r _ => r-1)
  · intro r hr
    simp only [Finset.mem_Icc] at hr ⊢
    omega
  · intro a _ b _ he; omega
  · intro r hr
    refine ⟨r+1, ?_, by omega⟩
    simp only [Finset.mem_Icc] at hr ⊢
    omega
  · intro _ _; rfl

theorem rectangle_tail {size threshold cap : Int} (hcap : size ≤ cap) :
    (∑ r ∈ Finset.Icc threshold cap, P082ExactCoreCount size r) =
      P082SaturatedCoreCount size threshold := by
  unfold P082SaturatedCoreCount
  rw [sum_range_finset]
  symm
  apply Finset.sum_subset
  · intro r hr
    simp only [Finset.mem_Icc] at hr ⊢
    omega
  · intro r hr hnot
    simp only [Finset.mem_Icc] at hr hnot
    exact exact_too_many (by omega)

theorem rectangle_split {size threshold cap : Int} (hcap : size ≤ cap) :
    (∑ r ∈ Finset.Icc threshold cap, P082ExactCoreCount size r) =
      P082ExactCoreCount size threshold + P082SaturatedCoreCount size (threshold+1) := by
  by_cases hh : threshold ≤ cap
  · have he : Finset.Icc threshold cap = insert threshold (Finset.Icc (threshold+1) cap) := by
      ext r
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [he, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), rectangle_tail hcap]
  · have he : Finset.Icc threshold cap = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hr
      simp only [Finset.mem_Icc] at hr
      omega
    have he' : Finset.Icc (threshold+1) cap = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hr
      simp only [Finset.mem_Icc] at hr
      omega
    rw [he, Finset.sum_empty, exact_too_many (show size < threshold by omega),
      ←rectangle_tail (threshold:=threshold+1) hcap, he', Finset.sum_empty]
    rfl

theorem saturated_recurrence {size k : Int} (hk : 2 ≤ k) :
    P082SaturatedCoreCount size k =
      P082SumRange 0 (size-1) (fun total => P082ExactCoreCount total (k-1)) +
      P082SumRange 0 (size-1) (fun total => P082SaturatedCoreCount total k) -
      (P082ExactCoreCount (size-2) (k-1) + P082SaturatedCoreCount (size-2) k) := by
  have hrec : (∑ r ∈ Finset.Icc k size, P082ExactCoreCount size r) =
      ∑ r ∈ Finset.Icc k size,
        ((∑ total ∈ Finset.Icc 0 (size-1), P082ExactCoreCount total (r-1)) -
          P082ExactCoreCount (size-2) (r-1)) := by
    apply Finset.sum_congr rfl
    intro r hr
    have hr' := (Finset.mem_Icc.mp hr).1
    rw [exact_recurrence (by omega : 2 ≤ r), sum_range_finset]
  have hinner (total : Int) (ht : total ∈ Finset.Icc 0 (size-1)) :
      (∑ r ∈ Finset.Icc k size, P082ExactCoreCount total (r-1)) =
        P082ExactCoreCount total (k-1) + P082SaturatedCoreCount total k := by
    rw [interval_shift, rectangle_split (Finset.mem_Icc.mp ht).2]
    have he : k-1+1 = k := by omega
    rw [he]
  have hlast : (∑ r ∈ Finset.Icc k size, P082ExactCoreCount (size-2) (r-1)) =
      P082ExactCoreCount (size-2) (k-1) + P082SaturatedCoreCount (size-2) k := by
    rw [interval_shift, rectangle_split (show size-2 ≤ size-1 by omega)]
    have he : k-1+1 = k := by omega
    rw [he]
  rw [Finset.sum_sub_distrib, Finset.sum_comm] at hrec
  rw [hlast] at hrec
  have hsum := Finset.sum_congr rfl hinner
  rw [hsum, Finset.sum_add_distrib] at hrec
  change P082SumRange k size (P082ExactCoreCount size) = _
  simpa only [sum_range_finset] using hrec

theorem saturated_recurrence_c {size k : Int} (hk : 2 ≤ k) :
    P082SaturatedCoreCount size k =
      P082PrefixCoreCount (size-1) (k-1) k -
        (if 3 ≤ size then P082ExactCoreCount (size-2) (k-1) else 0) +
      (P082PrefixCoreCount (size-1) k k -
        (if 3 ≤ size then P082SaturatedCoreCount (size-2) k else 0)) := by
  have h := saturated_recurrence (size:=size) hk
  unfold P082PrefixCoreCount
  have hkk : k-1 < k := by omega
  simp only [hkk, lt_self_iff_false, ite_true, ite_false]
  by_cases hs : 3 ≤ size
  · rw [if_pos hs]; omega
  · rw [if_neg hs]
    have he := exact_too_many (show size-2 < k-1 by omega)
    have hz : P082SaturatedCoreCount (size-2) k = 0 := sum_range_empty (by omega) _
    rw [he, hz] at h
    omega

end
end CF00P082
