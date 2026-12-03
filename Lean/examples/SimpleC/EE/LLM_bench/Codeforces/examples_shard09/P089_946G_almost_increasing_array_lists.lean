import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_compression
import Mathlib.Data.Int.Interval

namespace CF09P089
open AUXLib SumLib
noncomputable section
open Classical

theorem inc_pairwise (xs : List Int) : mono_inc xs ↔ xs.Pairwise (· < ·) := by
  induction xs with
  | nil => exact ⟨fun _ => by constructor, fun _ => mono_inc_nil⟩
  | cons x xs ih => rw [mono_inc_cons, List.pairwise_cons, Forall.iff_forall_mem, ih]

theorem inc_nodup {xs : List Int} (h : mono_inc xs) : xs.Nodup :=
  ((inc_pairwise xs).mp h).imp (fun hh => ne_of_lt hh)

theorem range_increasing (lo hi : Int) : mono_inc (Zrange lo hi) := by
  have hh : ∀ n : Nat, ∀ start : Int, mono_inc (Zrange_aux start n) := by
    intro n
    induction n with
    | zero => intro _; exact mono_inc_nil
    | succ n ih =>
      intro start
      apply (mono_inc_cons start _).mpr
      refine ⟨Forall.iff_forall_mem.mpr ?_, ih (start+1)⟩
      intro x hx
      have hb := In_Zrange_aux_lb n (start+1) x hx
      omega
  exact hh _ _

theorem inc_filter (p : Int → Bool) {xs : List Int} (h : mono_inc xs) : mono_inc (xs.filter p) := by
  apply (inc_pairwise _).mpr
  exact ((inc_pairwise _).mp h).filter p

theorem inc_gap {xs : List Int} {i j : Int} (h : mono_inc xs)
    (hi : 0 ≤ i) (hij : i ≤ j) (hj : j < Zlength xs) : Znth i xs 0+(j-i) ≤ Znth j xs 0 := by
  have aux : ∀ t : Nat, ∀ j : Int, j-i=t → i ≤ j → j < Zlength xs → Znth i xs 0+(j-i) ≤ Znth j xs 0 := by
    intro t
    induction t with
    | zero =>
      intro j he _ _
      have hh : j=i := by omega
      rw [hh]
      omega
    | succ t ih =>
      intro j he hij hj
      have hprev := ih (j-1) (by omega) (by omega) (by omega)
      have hstep := h (j-1) j (by omega) (by omega) hj
      omega
  exact aux (j-i).toNat j (by omega) hij hj

theorem range_length (lo hi : Int) (h : lo ≤ hi) : Zlength (Zrange lo hi)=hi-lo := by
  have hh : ∀ n : Nat, ∀ start : Int, (Zrange_aux start n).length=n := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih => intro start; simp only [Zrange_aux, List.length_cons, ih]
  unfold Zrange Zlength
  rw [hh]
  exact Int.toNat_of_nonneg (by omega)

def AgreeIndices (a b : List Int) : List Int :=
  (Zrange 0 (Zlength a)).filter (fun q => decide (Znth q a 0=Znth q b 0))
def DifferentIndices (a b : List Int) : List Int :=
  (Zrange 0 (Zlength a)).filter (fun q => decide (Znth q a 0 ≠ Znth q b 0))

theorem agree_membership {a b : List Int} {q : Int} : q ∈ AgreeIndices a b ↔
    (0 ≤ q ∧ q < Zlength a) ∧ Znth q a 0=Znth q b 0 := by
  simp only [AgreeIndices, List.mem_filter, decide_eq_true_eq, ←In_Zrange]

theorem different_membership {a b : List Int} {q : Int} : q ∈ DifferentIndices a b ↔
    (0 ≤ q ∧ q < Zlength a) ∧ Znth q a 0 ≠ Znth q b 0 := by
  simp only [DifferentIndices, List.mem_filter, decide_eq_true_eq, ←In_Zrange]

theorem difference_count_length (a b : List Int) : DifferenceCount a b=Zlength (DifferentIndices a b) := by
  have he : {q : Int | (0 ≤ q ∧ q < Zlength a) ∧ Znth q a 0 ≠ Znth q b 0} =
      ((DifferentIndices a b).toFinset : Set Int) := by
    ext q
    simp only [Set.mem_setOf_eq, Finset.mem_coe, List.mem_toFinset, different_membership]
  unfold DifferenceCount
  have hnd : (DifferentIndices a b).Nodup := (NoDup_Zrange 0 (Zlength a)).filter _
  rw [he, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd]
  rfl

theorem filter_complement_length (xs : List Int) (P : Int → Prop) [DecidablePred P] :
    (xs.filter (fun x => decide (P x))).length + (xs.filter (fun x => decide (¬P x))).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : P x <;> simp only [List.filter_cons, hx, not_true_eq_false, not_false_eq_true,
      decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false, List.length_cons] <;> omega

theorem agree_count (a b : List Int) : Zlength (AgreeIndices a b)+DifferenceCount a b=Zlength a := by
  rw [difference_count_length]
  have hh := filter_complement_length (Zrange 0 (Zlength a)) (fun q => Znth q a 0=Znth q b 0)
  have hl := range_length 0 (Zlength a) (Zlength_nonneg a)
  change ((AgreeIndices a b).length : Int)+((DifferentIndices a b).length : Int)=Zlength a
  change ((Zrange 0 (Zlength a)).length : Int)=Zlength a-0 at hl
  change (AgreeIndices a b).length+(DifferentIndices a b).length=(Zrange 0 (Zlength a)).length at hh
  omega

theorem count_agree_bound {a b s : List Int} (hnd : s.Nodup)
    (hs : ∀ x ∈ s, (0 ≤ x ∧ x < Zlength a) ∧ Znth x a 0=Znth x b 0) :
    DifferenceCount a b+Zlength s ≤ Zlength a := by
  have hsub : s.toFinset ⊆ (AgreeIndices a b).toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr (agree_membership.mpr (hs x (List.mem_toFinset.mp hx)))
  have hc := Finset.card_le_card hsub
  have hnd' : (AgreeIndices a b).Nodup := (NoDup_Zrange 0 (Zlength a)).filter _
  rw [List.toFinset_card_of_nodup hnd,
    List.toFinset_card_of_nodup hnd'] at hc
  have hh := agree_count a b
  change ((AgreeIndices a b).length : Int)+DifferenceCount a b=Zlength a at hh
  change DifferenceCount a b+(s.length : Int) ≤ Zlength a
  omega

theorem agree_set (a b : List Int) : ∃ s : List Int, mono_inc s ∧
    Zlength s=Zlength a-DifferenceCount a b ∧
    ∀ x, x ∈ s ↔ (0 ≤ x ∧ x < Zlength a) ∧ Znth x a 0=Znth x b 0 := by
  refine ⟨AgreeIndices a b, inc_filter _ (range_increasing _ _), ?_, fun _ => agree_membership⟩
  have h := agree_count a b
  omega

theorem inc_range_length_bound {xs : List Int} {n : Int} (hn : 0 ≤ n) (h : mono_inc xs)
    (hb : ∀ q, 0 ≤ q ∧ q < Zlength xs → 0 ≤ Znth q xs 0 ∧ Znth q xs 0 < n) : Zlength xs ≤ n := by
  have hsub : xs.toFinset ⊆ Finset.Ico 0 n := by
    intro x hx
    obtain ⟨q, hq, he⟩ := member_index (List.mem_toFinset.mp hx)
    apply Finset.mem_Ico.mpr
    simpa only [he] using hb q hq
  have hc := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (inc_nodup h), Int.card_Ico] at hc
  change (xs.length : Int) ≤ n
  omega

end
end CF09P089
