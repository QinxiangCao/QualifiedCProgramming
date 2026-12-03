import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_block_charge

namespace CF00P089
open AUXLib
noncomputable section
open Classical
set_option maxHeartbeats 500000

theorem profile_charge_set (lengths : List Int) : ∀ starts : List Int,
    Zlength starts=Zlength lengths → mono_inc starts →
    (∀ q, 0 ≤ q ∧ q < Zlength lengths → InteriorOneBlock a (Znth q starts 0) (Znth q starts 0+Znth q lengths 0)) →
    ∃ edges : Set Int, edges.Finite ∧
      (∀ i, i ∈ edges ↔ ∃ q, (0 ≤ q ∧ q < Zlength lengths) ∧ Znth q starts 0-1 ≤ i ∧ i < Znth q starts 0+Znth q lengths 0) ∧
      (edges.ncard : Int)=ListLib.sum (lengths.map (fun len => len+1)) := by
  induction lengths with
  | nil =>
    intro starts hl hm hb
    refine ⟨∅,Set.finite_empty,?_,?_⟩
    · intro i
      constructor
      · exact False.elim
      · rintro ⟨q,hq,hb⟩
        have hz : Zlength ([] : List Int)=0 := rfl
        omega
    · rw [Set.ncard_empty]; rfl
  | cons len lengths ih =>
    intro starts hl hm hb
    cases starts with
    | nil =>
      simp only [Zlength_nil,Zlength_cons] at hl
      have := Zlength_nonneg lengths
      omega
    | cons start starts =>
      obtain ⟨hlt,hmt,hbt,hhead,hsep⟩ := profile_tail hl hm hb
      obtain ⟨tail,htf,htmem,htcard⟩ := ih starts hlt hmt hbt
      let head : Set Int := Set.Ico (start-1) (start+len)
      have hhf : head.Finite := Set.finite_Ico _ _
      have hd : Disjoint head tail := by
        apply Set.disjoint_left.mpr
        intro i hi ht
        obtain ⟨q,hq,hlo,hhi⟩ := (htmem i).mp ht
        have hs := hsep q hq
        change start-1 ≤ i ∧ i < start+len at hi
        omega
      refine ⟨head ∪ tail,hhf.union htf,?_,?_⟩
      · intro i
        constructor
        · intro hi
          rcases hi with hh | ht
          · refine ⟨0,?_,?_⟩
            · simp only [Zlength_cons]
              have := Zlength_nonneg lengths
              omega
            · simpa only [Znth0_cons] using hh
          · obtain ⟨q,hq,hb⟩ := (htmem i).mp ht
            refine ⟨q+1,?_,?_⟩
            · simp only [Zlength_cons]
              omega
            · simpa only [Znth_cons 0 (q+1) start starts (by omega),Znth_cons 0 (q+1) len lengths (by omega),Int.add_sub_cancel] using hb
        · rintro ⟨q,hq,hb⟩
          by_cases he : q=0
          · left
            simpa only [he,Znth0_cons] using hb
          · right
            apply (htmem i).mpr
            refine ⟨q-1,?_,?_⟩
            · simp only [Zlength_cons] at hq
              omega
            · simpa only [Znth_cons 0 q start starts (by omega),Znth_cons 0 q len lengths (by omega)] using hb
      · have hc := Set.ncard_union_eq hd hhf htf
        have hhcard : (head.ncard : Int)=len+1 := by
          have hb := hhead.1
          have hc' := interval_card (show start-1 ≤ start+len by omega)
          change (head.ncard : Int)=start+len-(start-1) at hc'
          omega
        simp only [List.map_cons,ListLib.sum,AUXLib.sum,List.foldr_cons]
        change ((head ∪ tail).ncard : Int)=len+1+ListLib.sum (lengths.map (fun len => len+1))
        omega

end
end CF00P089
