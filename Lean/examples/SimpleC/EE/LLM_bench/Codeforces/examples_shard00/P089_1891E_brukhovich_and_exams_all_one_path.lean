import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_counting
import Mathlib.Data.Set.Finite.Lemmas

namespace CF00P089
open AUXLib
noncomputable section
open Classical

theorem path_nonboth_lower {n k : Int} (chosen : Int → Prop)
    (hk : 1 ≤ k ∧ k ≤ n)
    (hc : (Set.ncard {i : Int | (0 ≤ i ∧ i < n) ∧ chosen i} : Int) ≤ k) :
    n-k ≤ (Set.ncard {i : Int | (0 ≤ i ∧ i < n-1) ∧ ¬(chosen i ∧ chosen (i+1))} : Int) := by
  let vertices : Set Int := {i | (0 ≤ i ∧ i < n) ∧ chosen i}
  let edges : Set Int := {i | (0 ≤ i ∧ i < n-1) ∧ chosen i ∧ chosen (i+1)}
  let path : Set Int := Set.Ico 0 (n-1)
  have hvf : vertices.Finite := bounded_finite 0 n chosen
  have hpf : path.Finite := Set.finite_Ico 0 (n-1)
  have hev : edges ⊆ vertices := by
    intro i hi
    exact ⟨by have := hi.1; omega,hi.2.1⟩
  have hep : edges ⊆ path := fun _ hi => hi.1
  have hecount : (edges.ncard : Int) ≤ k-1 := by
    rcases vertices.eq_empty_or_nonempty with hempty | hnon
    · have he : edges=∅ := Set.eq_empty_of_subset_empty (hempty ▸ hev)
      rw [he,Set.ncard_empty]
      omega
    · obtain ⟨v,hv,hmax⟩ := Set.exists_max_image vertices (fun x => x) hvf hnon
      have hve : v ∉ edges := by
        intro he
        have hn : v+1 ∈ vertices := ⟨by have := he.1; omega,he.2.2⟩
        have hm := hmax (v+1) hn
        try dsimp only at hm
        omega
      have hproper : edges ⊂ vertices := ⟨hev,fun h => hve (h hv)⟩
      have ht := Set.ncard_lt_ncard hproper hvf
      change (vertices.ncard : Int) ≤ k at hc
      omega
  have htotal := Set.ncard_diff_add_ncard_of_subset hep hpf
  have hcard : (path.ncard : Int)=n-1 := by
    simpa only [sub_zero] using interval_card (lo:=0) (hi:=n-1) (by omega)
  have heq : {i : Int | (0 ≤ i ∧ i < n-1) ∧ ¬(chosen i ∧ chosen (i+1))}=path\edges := by
    ext i
    change (_ ∧ ¬_) ↔ (_ ∧ ¬(_ ∧ _))
    constructor
    · intro h
      exact ⟨h.1,fun hh => h.2 hh.2⟩
    · intro h
      exact ⟨h.1,fun hh => h.2 ⟨h.1,hh⟩⟩
  rw [heq]
  omega

theorem all_one_edge {a result : List Int} (chosen : Int → Prop) {i : Int}
    (hall : ∀ j, 0 ≤ j ∧ j < Zlength a → Znth j a 0=1)
    (hv : ∀ j, 0 ≤ j ∧ j < Zlength a → Znth j result 0=if chosen j then 0 else Znth j a 0)
    (hi : 0 ≤ i ∧ i < Zlength a-1) :
    Z.gcd (Znth i result 0) (Znth (i+1) result 0)=1 ↔ ¬(chosen i ∧ chosen (i+1)) := by
  rw [hv i (by omega),hv (i+1) (by omega),hall i (by omega),hall (i+1) (by omega)]
  by_cases h0 : chosen i <;> by_cases h1 : chosen (i+1) <;>
    simp only [h0,h1,if_pos,if_neg,not_false_eq_true,true_and,and_true,false_and,and_false,not_true_eq_false]
  all_goals decide

theorem all_one_candidate_lower {a result : List Int} {k sad : Int}
    (hk : 1 ≤ k ∧ k ≤ Zlength a)
    (hall : ∀ j, 0 ≤ j ∧ j < Zlength a → Znth j a 0=1)
    (hf : SimplifiedExams a k result) (hs : ExamSadness result sad) : Zlength a-k ≤ sad := by
  rcases hf with ⟨chosen,hr,hc,hl,hv⟩
  have he : {i : Int | (0 ≤ i ∧ i < Zlength result-1) ∧ Z.gcd (Znth i result 0) (Znth (i+1) result 0)=1}=
      {i : Int | (0 ≤ i ∧ i < Zlength a-1) ∧ ¬(chosen i ∧ chosen (i+1))} := by
    ext i
    simp only [Set.mem_setOf_eq,hl]
    exact and_congr_right (fun hi => all_one_edge chosen hall hv hi)
  unfold ExamSadness at hs
  rw [he] at hs
  rw [hs]
  exact path_nonboth_lower chosen hk hc

end
end CF00P089
