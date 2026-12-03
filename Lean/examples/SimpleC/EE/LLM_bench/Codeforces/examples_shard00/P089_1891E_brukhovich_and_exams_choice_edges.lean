import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_choices

namespace CF00P089
open AUXLib
noncomputable section
open Classical

def ChoiceEdge (a : List Int) (chosen : Int → Prop) (i : Int) : Prop :=
  (0 ≤ i ∧ i < Zlength a-1) ∧
    Z.gcd (if chosen i then 0 else Znth i a 0) (if chosen (i+1) then 0 else Znth (i+1) a 0)=1

def RemovedEdge (a : List Int) (chosen : Int → Prop) (i : Int) : Prop :=
  AdjacentCoprime a i ∧ ¬ChoiceEdge a chosen i

theorem gcd_zero_left_nonnegative {y : Int} (h : 0 ≤ y) : Z.gcd 0 y=y := by
  rw [Z.gcd_0_l]
  exact (Z.abs_eq_iff y).2 h

theorem gcd_zero_right_nonnegative {x : Int} (h : 0 ≤ x) : Z.gcd x 0=x := by
  rw [Z.gcd_0_r]
  exact (Z.abs_eq_iff x).2 h

theorem transformed_gcd_cases (x y : Int) (left right : Prop)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hg : Z.gcd x y=1) :
    Z.gcd (if left then 0 else x) (if right then 0 else y)=1 ↔
      (¬left ∧ ¬right) ∨ (left ∧ ¬right ∧ y=1) ∨ (¬left ∧ right ∧ x=1) := by
  by_cases hl : left <;> by_cases hr : right <;>
    simp only [hl,hr,if_pos,if_neg,not_false_eq_true,not_true_eq_false,true_and,false_and,and_true,and_false,false_or,or_false]
  · decide
  · rw [gcd_zero_left_nonnegative hy]
  · rw [gcd_zero_right_nonnegative hx]
  · exact ⟨fun _ => True.intro,fun _ => hg⟩

theorem transformed_gcd_original (x y : Int) (left right : Prop)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hg : Z.gcd (if left then 0 else x) (if right then 0 else y)=1) : Z.gcd x y=1 := by
  by_cases hl : left <;> by_cases hr : right <;> simp only [if_pos,if_neg,hl,hr,ite_true,ite_false] at hg
  · exact False.elim ((by decide : Z.gcd 0 0 ≠ 1) hg)
  · rw [gcd_zero_left_nonnegative hy] at hg
    rw [hg]
    simp only [Z.gcd,Int.gcd_one_right]
    rfl
  · rw [gcd_zero_right_nonnegative hx] at hg
    rw [hg]
    simp only [Z.gcd,Int.gcd_one_left]
    rfl
  · exact hg

theorem choice_edge_original {a : List Int} {chosen : Int → Prop} {i : Int}
    (hn : ∀ j, 0 ≤ j ∧ j < Zlength a → 0 ≤ Znth j a 0)
    (h : ChoiceEdge a chosen i) : AdjacentCoprime a i := by
  exact ⟨h.1,transformed_gcd_original _ _ _ _ (hn i (by have := h.1; omega))
    (hn (i+1) (by have := h.1; omega)) h.2⟩

theorem materialize_sadness {a result : List Int} {chosen : Int → Prop} {sad : Int}
    (hl : Zlength result=Zlength a)
    (hv : ∀ j, 0 ≤ j ∧ j < Zlength a → Znth j result 0=if chosen j then 0 else Znth j a 0) :
    ExamSadness result sad ↔ sad=(Set.ncard {i : Int | ChoiceEdge a chosen i} : Int) := by
  have he : {i : Int | AdjacentCoprime result i}={i : Int | ChoiceEdge a chosen i} := by
    ext i
    change ((0 ≤ i ∧ i < Zlength result-1) ∧ Z.gcd (Znth i result 0) (Znth (i+1) result 0)=1) ↔ _
    rw [hl]
    apply and_congr_right
    intro hi
    rw [hv i (by omega),hv (i+1) (by omega)]
  change (sad=(Set.ncard {i : Int | AdjacentCoprime result i} : Int)) ↔ _
  rw [he]

theorem sadness_partition {a : List Int} {chosen : Int → Prop} {base : Int}
    (hn : ∀ j, 0 ≤ j ∧ j < Zlength a → 0 ≤ Znth j a 0) (hb : ExamSadness a base) :
    base=(Set.ncard {i : Int | ChoiceEdge a chosen i} : Int)+
      (Set.ncard {i : Int | RemovedEdge a chosen i} : Int) := by
  let orig : Set Int := {i | AdjacentCoprime a i}
  let kept : Set Int := {i | ChoiceEdge a chosen i}
  have hf : orig.Finite := (Set.finite_Ico 0 (Zlength a-1)).subset (fun _ h => h.1)
  have hsub : kept ⊆ orig := fun _ h => choice_edge_original hn h
  have hc := Set.ncard_diff_add_ncard_of_subset hsub hf
  have he : orig \ kept={i : Int | RemovedEdge a chosen i} := rfl
  rw [he] at hc
  change base=(orig.ncard : Int) at hb
  change base=(kept.ncard : Int)+_
  omega

theorem removed_endpoint {a : List Int} {chosen : Int → Prop} {i : Int}
    (h : RemovedEdge a chosen i) : chosen i ∨ chosen (i+1) := by
  by_cases hl : chosen i
  · exact Or.inl hl
  by_cases hr : chosen (i+1)
  · exact Or.inr hr
  apply False.elim
  apply h.2
  refine ⟨h.1.1,?_⟩
  simpa only [if_neg hl,if_neg hr] using h.1.2

end
end CF00P089
