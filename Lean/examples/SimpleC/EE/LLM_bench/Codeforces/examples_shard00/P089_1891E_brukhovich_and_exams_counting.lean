import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_scans
import Mathlib.Data.Int.Interval

namespace CF00P089
open AUXLib MaxMinLib
noncomputable section
open Classical

theorem interval_card {lo hi : Int} (h : lo ≤ hi) :
    (Set.ncard {i : Int | lo ≤ i ∧ i < hi} : Int)=hi-lo := by
  have he : {i : Int | lo ≤ i ∧ i < hi}=(↑(Finset.Ico lo hi) : Set Int) := by
    ext i
    simp only [Set.mem_setOf_eq,Finset.mem_coe,Finset.mem_Ico]
  rw [he,Set.ncard_coe_finset,Int.card_Ico_of_le lo hi h]

theorem bounded_finite (lo hi : Int) (p : Int → Prop) :
    {i : Int | (lo ≤ i ∧ i < hi) ∧ p i}.Finite :=
  (Set.finite_Ico lo hi).subset (fun _ h => h.1)

theorem bounded_card_le {lo hi : Int} {p : Int → Prop} (h : lo ≤ hi) :
    (Set.ncard {i : Int | (lo ≤ i ∧ i < hi) ∧ p i} : Int) ≤ hi-lo := by
  have hc := Set.ncard_le_ncard (show {i : Int | (lo ≤ i ∧ i < hi) ∧ p i} ⊆ Set.Ico lo hi from fun _ h => h.1) (Set.finite_Ico lo hi)
  have he : (Set.ncard (Set.Ico lo hi) : Int)=hi-lo := interval_card h
  omega

theorem sadness_bounds {a : List Int} {sad : Int} (hn : 1 ≤ Zlength a)
    (h : ExamSadness a sad) : 0 ≤ sad ∧ sad < Zlength a := by
  have hc := bounded_card_le (lo:=0) (hi:=Zlength a-1)
    (p:=fun i => Z.gcd (Znth i a 0) (Znth (i+1) a 0)=1) (by omega)
  unfold ExamSadness at h
  dsimp only at hc
  omega

theorem full_budget_zero (a : List Int) : Spec (Zlength a) a 0 := by
  let result : List Int := List.replicate a.length 0
  have hlen : Zlength result=Zlength a := by
    change (List.length (List.replicate a.length (0 : Int)) : Int)=(a.length : Int)
    rw [List.length_replicate]
  have hv : ∀ i, Znth i result 0=0 := fun i => Znth_repeat 0 a.length i
  have hf : SimplifiedExams a (Zlength a) result := by
    refine ⟨fun i => 0 ≤ i ∧ i < Zlength a, fun _ h => h, ?_,hlen,?_⟩
    · have he : {i : Int | (0 ≤ i ∧ i < Zlength a) ∧ (0 ≤ i ∧ i < Zlength a)}=
          {i : Int | 0 ≤ i ∧ i < Zlength a} := by ext i; exact and_self_iff
      rw [he,interval_card (show 0 ≤ Zlength a from by change 0 ≤ (a.length : Int); omega)]
      omega
    · intro i hi
      simp only [if_pos hi,hv]
  have hs : ExamSadness result 0 := by
    have he : {i : Int | (0 ≤ i ∧ i < Zlength result-1) ∧ Z.gcd (Znth i result 0) (Znth (i+1) result 0)=1}=∅ := by
      ext i
      simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false,hv]
      change ((0 ≤ i ∧ i < Zlength result-1) ∧ (0 : Int)=1) ↔ False
      constructor
      · intro h
        exact (by decide : (0 : Int) ≠ 1) h.2
      · exact False.elim
    unfold ExamSadness
    rw [he,Set.ncard_empty]
    rfl
  exact evidence_spec ⟨result,hf,hs,fun _ _ _ h => sadness_nonnegative h⟩

end
end CF00P089
