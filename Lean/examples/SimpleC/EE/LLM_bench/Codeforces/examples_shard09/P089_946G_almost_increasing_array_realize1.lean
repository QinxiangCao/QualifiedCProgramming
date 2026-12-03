import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_realize0

namespace CF09P089
open AUXLib

theorem sublist_length (lo hi : Int) (b : List Int) (hl : 0 ≤ lo ∧ lo ≤ hi) (hh : hi ≤ Zlength b) :
    Zlength (sublist lo hi b)=hi-lo := ListLib.Zlength_sublist lo hi b hl hh

def RemoveAt (b : List Int) (d : Int) : List Int := sublist 0 d b ++ sublist (d+1) (Zlength b) b

theorem remove_length {b : List Int} {d : Int} (hd : 0 ≤ d ∧ d < Zlength b) :
    Zlength (RemoveAt b d)=Zlength b-1 := by
  rw [RemoveAt, Zlength_app, sublist_length 0 d b (by omega) (by omega),
    sublist_length (d+1) (Zlength b) b (by omega) (by omega)]
  omega

theorem remove_read {b : List Int} {d q : Int} (hd : 0 ≤ d ∧ d < Zlength b)
    (hq : 0 ≤ q ∧ q < Zlength b-1) : Znth q (RemoveAt b d) 0=Znth (if q < d then q else q+1) b 0 := by
  have hl : Zlength (sublist 0 d b)=d := by
    rw [sublist_length 0 d b (by omega) (by omega)]; omega
  unfold RemoveAt
  by_cases h : q < d
  · rw [if_pos h, append_read _ _ q (by omega), Znth_sublist 0 0 q d b (by omega) (by omega), add_zero]
  · rw [if_neg h, app_Znth2 0 _ _ q (by omega), hl,
      Znth_sublist 0 (d+1) (q-d) (Zlength b) b (by omega) (by omega)]
    congr 1
    omega

theorem remove_read_at {b : List Int} {d i : Int} (hd : 0 ≤ d ∧ d < Zlength b)
    (hi : 0 ≤ i ∧ i < Zlength b) (hne : i ≠ d) :
    (0 ≤ (if d < i then i-1 else i) ∧ (if d < i then i-1 else i) < Zlength b-1) ∧
    Znth (if d < i then i-1 else i) (RemoveAt b d) 0=Znth i b 0 := by
  have hb : 0 ≤ (if d < i then i-1 else i) ∧ (if d < i then i-1 else i) < Zlength b-1 := by
    split_ifs <;> omega
  refine ⟨hb, ?_⟩
  rw [remove_read hd hb]
  congr 1
  split_ifs <;> omega

theorem keep1_realize {a s : List Int} {d : Int} (h : Keep1List a d s) :
    ∃ b, Zlength b=Zlength a ∧ AlmostIncreasing b ∧ DifferenceCount a b+Zlength s+1 ≤ Zlength a := by
  let M := PrefixMax (KeyShift a d) s (KeyShift a d (Znth 0 s 0))
  let g := fun i => if i=d then Znth d a 0 else i-(if d < i then 1 else 0)+M i
  obtain ⟨b,hlen,hread⟩ := build_list g (Zlength_nonneg a)
  have hinc : ∀ i j, (0 ≤ i ∧ i < Zlength a) → (0 ≤ j ∧ j < Zlength a) →
      i ≠ d → j ≠ d → i < j → Znth i b 0 < Znth j b 0 := by
    intro i j hi hj hid hjd hij
    rw [hread i hi,hread j hj]
    dsimp only [g]
    rw [if_neg hid,if_neg hjd]
    have hm := prefixmax_mono (KeyShift a d) s (KeyShift a d (Znth 0 s 0)) (le_of_lt hij)
    change M i ≤ M j at hm
    split_ifs <;> omega
  have hagree : ∀ x ∈ s, Znth x a 0=Znth x b 0 := by
    intro x hx
    obtain ⟨hb,hne⟩ := keep1_member h hx
    rw [hread x hb]
    dsimp only [g]
    rw [if_neg hne]
    have hm : M x=KeyShift a d x := prefixmax_exact h.2.1 h.2.2.2 hx
    rw [hm]
    unfold KeyShift KeyAt
    omega
  have hdkeep : Znth d a 0=Znth d b 0 := by
    rw [hread d h.1]
    dsimp only [g]
    rw [if_pos rfl]
  refine ⟨b,hlen,Or.inr ⟨d,by have := h.1; omega,?_⟩,?_⟩
  · change mono_inc (RemoveAt b d)
    intro p q hp hpq hq
    have hd : 0 ≤ d ∧ d < Zlength b := by have := h.1; omega
    rw [remove_length hd] at hq
    rw [remove_read hd (by omega),remove_read hd (by omega)]
    split_ifs <;> apply hinc <;> omega
  · have hnd : (d::s).Nodup := List.nodup_cons.mpr ⟨fun hx => (keep1_member h hx).2 rfl, inc_nodup h.2.1⟩
    have hc := count_agree_bound (a:=a) (b:=b) hnd (by
      intro x hx
      rcases List.mem_cons.mp hx with he | hs
      · subst x; exact ⟨h.1,hdkeep⟩
      · exact ⟨(keep1_member h hs).1,hagree x hs⟩)
    rw [Zlength_cons] at hc
    omega

end CF09P089
