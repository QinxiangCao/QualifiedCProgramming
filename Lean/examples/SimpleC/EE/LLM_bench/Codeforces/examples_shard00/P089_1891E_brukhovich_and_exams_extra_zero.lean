import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_one_propagation

namespace CF00P089
open AUXLib
noncomputable section
open Classical

theorem choice_edge_monotone {a : List Int} {old new : Int → Prop}
    (hn : ∀ j, 0 ≤ j ∧ j < Zlength a → 0 ≤ Znth j a 0)
    (hsub : ∀ j, old j → new j) {i : Int} (he : ChoiceEdge a new i) : ChoiceEdge a old i := by
  have hval : ∀ j, (if new j then (0 : Int) else Znth j a 0)=
      (if new j then 0 else (if old j then 0 else Znth j a 0)) := by
    intro j
    by_cases hd : new j
    · simp only [if_pos hd]
    · have hc : ¬old j := fun h => hd (hsub j h)
      simp only [if_neg hd,if_neg hc]
  have holdn : ∀ j, 0 ≤ j ∧ j < Zlength a → 0 ≤ (if old j then (0 : Int) else Znth j a 0) := by
    intro j hj
    split_ifs
    · exact le_refl 0
    · exact hn j hj
  refine ⟨he.1,?_⟩
  have hg := he.2
  rw [hval i,hval (i+1)] at hg
  exact transformed_gcd_original _ _ _ _ (holdn i (by have := he.1; omega))
    (holdn (i+1) (by have := he.1; omega)) hg

theorem extra_zero_reduces {a : List Int} {chosen : Int → Prop}
    (hn : ∀ j, 0 ≤ j ∧ j < Zlength a → 0 ≤ Znth j a 0)
    (hnon : ∃ j, (0 ≤ j ∧ j < Zlength a) ∧ Znth j a 0 ≠ 1)
    (hpositive : 0 < Set.ncard {i : Int | ChoiceEdge a chosen i}) :
    ∃ q, (0 ≤ q ∧ q < Zlength a) ∧ ¬chosen q ∧
      Set.ncard {i : Int | ChoiceEdge a (fun j => chosen j ∨ j=q) i} <
        Set.ncard {i : Int | ChoiceEdge a chosen i} := by
  obtain ⟨result,hl,hv⟩ := materialize_choice a chosen
  have hrn : ∀ j, 0 ≤ j ∧ j < Zlength a → 0 ≤ Znth j result 0 := by
    intro j hj
    rw [hv j hj]
    split_ifs
    · exact le_refl 0
    · exact hn j hj
  have hrnon : ∃ j, (0 ≤ j ∧ j < Zlength result) ∧ Znth j result 0 ≠ 1 := by
    obtain ⟨j,hj,hjv⟩ := hnon
    refine ⟨j,by omega,?_⟩
    rw [hv j hj]
    split_ifs
    · omega
    · exact hjv
  have hrs : ExamSadness result (Set.ncard {i : Int | ChoiceEdge a chosen i} : Int) :=
    (materialize_sadness hl hv).mpr rfl
  obtain ⟨i,hi,hleft | hright⟩ := sad_edge_nonone_endpoint hrnon hrs (by omega)
  · let q := i+1
    have hq : 0 ≤ q ∧ q < Zlength a := by have := hi.1; dsimp only [q]; omega
    have hnot : ¬chosen q := by
      intro hc
      have hz : Znth q result 0=0 := by rw [hv q hq,if_pos hc]
      have hg := hi.2
      change Z.gcd (Znth i result 0) (Znth q result 0)=1 at hg
      rw [hz,gcd_zero_right_nonnegative (hrn i (by have := hi.1; omega))] at hg
      exact hleft hg
    refine ⟨q,hq,hnot,?_⟩
    have hfinite : {j : Int | ChoiceEdge a chosen j}.Finite := (Set.finite_Ico 0 (Zlength a-1)).subset (fun _ h => h.1)
    have hsub : {j : Int | ChoiceEdge a (fun v => chosen v ∨ v=q) j} ⊆ {j : Int | ChoiceEdge a chosen j} :=
      fun _ h => choice_edge_monotone (old:=chosen) (new:=fun v => chosen v ∨ v=q) hn (fun _ h => Or.inl h) h
    apply Set.ncard_lt_ncard ⟨hsub,?_⟩ hfinite
    intro hback
    have hold : ChoiceEdge a chosen i := by
      refine ⟨by have := hi.1; omega,?_⟩
      rw [←hv i (by have := hi.1; omega),←hv (i+1) hq]
      exact hi.2
    have hnew := hback hold
    have hg := hnew.2
    have hni : ¬(i=q) := by dsimp only [q]; omega
    have hEq : (chosen i ∨ i=q) ↔ chosen i := or_iff_left hni
    simp only [hEq,if_pos (show chosen (i+1) ∨ i+1=q from Or.inr rfl)] at hg
    rw [←hv i (by have := hi.1; omega),gcd_zero_right_nonnegative (hrn i (by have := hi.1; omega))] at hg
    exact hleft hg
  · let q := i
    have hq : 0 ≤ q ∧ q < Zlength a := by have := hi.1; dsimp only [q]; omega
    have hnot : ¬chosen q := by
      intro hc
      have hz : Znth q result 0=0 := by rw [hv q hq,if_pos hc]
      have hg := hi.2
      change Z.gcd (Znth q result 0) (Znth (i+1) result 0)=1 at hg
      rw [hz,gcd_zero_left_nonnegative (hrn (i+1) (by have := hi.1; omega))] at hg
      exact hright hg
    refine ⟨q,hq,hnot,?_⟩
    have hfinite : {j : Int | ChoiceEdge a chosen j}.Finite := (Set.finite_Ico 0 (Zlength a-1)).subset (fun _ h => h.1)
    have hsub : {j : Int | ChoiceEdge a (fun v => chosen v ∨ v=q) j} ⊆ {j : Int | ChoiceEdge a chosen j} :=
      fun _ h => choice_edge_monotone (old:=chosen) (new:=fun v => chosen v ∨ v=q) hn (fun _ h => Or.inl h) h
    apply Set.ncard_lt_ncard ⟨hsub,?_⟩ hfinite
    intro hback
    have hold : ChoiceEdge a chosen i := by
      refine ⟨by have := hi.1; omega,?_⟩
      rw [←hv i hq,←hv (i+1) (by have := hi.1; omega)]
      exact hi.2
    have hnew := hback hold
    have hg := hnew.2
    have hni : ¬(i+1=q) := by dsimp only [q]; omega
    have hEq : (chosen (i+1) ∨ i+1=q) ↔ chosen (i+1) := or_iff_left hni
    simp only [hEq,if_pos (show chosen i ∨ i=q from Or.inr rfl)] at hg
    rw [←hv (i+1) (by have := hi.1; omega),gcd_zero_left_nonnegative (hrn (i+1) (by have := hi.1; omega))] at hg
    exact hright hg

end
end CF00P089
