import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_all_one_path

namespace CF00P089
open AUXLib
noncomputable section
open Classical

theorem materialize_choice (a : List Int) (chosen : Int → Prop) :
    ∃ result : List Int, Zlength result=Zlength a ∧
      ∀ i, 0 ≤ i ∧ i < Zlength a → Znth i result 0=if chosen i then 0 else Znth i a 0 := by
  let f : Int → Int := fun i => if chosen i then 0 else Znth i a 0
  let result := List.ofFn (fun i : Fin a.length => f (i.val : Int))
  refine ⟨result,?_,?_⟩
  · change (List.length (List.ofFn _) : Int)=(a.length : Int)
    rw [List.length_ofFn]
  · intro i hi
    have hn : i.toNat < a.length := by change 0 ≤ i ∧ i < (a.length : Int) at hi; omega
    have hir : i.toNat < result.length := by simpa only [result,List.length_ofFn] using hn
    change result.getD i.toNat 0=f i
    rw [List.getD,List.getElem?_eq_getElem hir,Option.getD_some]
    change (List.ofFn (fun j : Fin a.length => f (j.val : Int)))[i.toNat]=f i
    rw [List.getElem_ofFn]
    congr 1
    change (i.toNat : Int)=i
    omega

theorem all_one_optimum {a : List Int} {k : Int}
    (hk : 1 ≤ k ∧ k ≤ Zlength a)
    (hall : ∀ i, 0 ≤ i ∧ i < Zlength a → Znth i a 0=1) : Spec k a (Zlength a-k) := by
  let chosen : Int → Prop := fun i => 0 ≤ i ∧ i < k
  obtain ⟨result,hl,hv⟩ := materialize_choice a chosen
  have hcard : (Set.ncard {i : Int | (0 ≤ i ∧ i < Zlength a) ∧ chosen i} : Int)=k := by
    have he : {i : Int | (0 ≤ i ∧ i < Zlength a) ∧ chosen i}={i : Int | 0 ≤ i ∧ i < k} := by
      ext i
      change ((0 ≤ i ∧ i < Zlength a) ∧ (0 ≤ i ∧ i < k)) ↔ (0 ≤ i ∧ i < k)
      omega
    rw [he,interval_card (show 0 ≤ k by omega),sub_zero]
  have hf : SimplifiedExams a k result :=
    ⟨chosen,fun i hi => ⟨hi.1,by have := hi.2; omega⟩,by rw [hcard],hl,hv⟩
  have he : {i : Int | (0 ≤ i ∧ i < Zlength result-1) ∧ Z.gcd (Znth i result 0) (Znth (i+1) result 0)=1}=
      {i : Int | k-1 ≤ i ∧ i < Zlength a-1} := by
    ext i
    simp only [Set.mem_setOf_eq,hl]
    constructor
    · intro h
      have hn := (all_one_edge chosen hall hv h.1).mp h.2
      change ¬((0 ≤ i ∧ i < k) ∧ (0 ≤ i+1 ∧ i+1 < k)) at hn
      exact ⟨by have := h.1; omega,h.1.2⟩
    · intro h
      have hi : 0 ≤ i ∧ i < Zlength a-1 := by omega
      refine ⟨hi,(all_one_edge chosen hall hv hi).mpr ?_⟩
      change ¬((0 ≤ i ∧ i < k) ∧ (0 ≤ i+1 ∧ i+1 < k))
      omega
  have hs : ExamSadness result (Zlength a-k) := by
    unfold ExamSadness
    rw [he,interval_card (show k-1 ≤ Zlength a-1 by omega)]
    omega
  exact evidence_spec ⟨result,hf,hs,fun other sad hother hsad => all_one_candidate_lower hk hall hother hsad⟩

end
end CF00P089
