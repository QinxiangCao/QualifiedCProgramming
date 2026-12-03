import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_lists

namespace CF09P089
open AUXLib

theorem append_read (xs ys : List Int) (q : Int) (hq : 0 ≤ q ∧ q < Zlength xs) :
    Znth q (xs++ys) 0=Znth q xs 0 := ListLib.app_Znth1 0 xs ys q hq

theorem snoc_length (xs : List Int) (x : Int) : Zlength (xs++[x])=Zlength xs+1 := by
  rw [Zlength_app]; rfl
theorem snoc_last (xs : List Int) (x : Int) : Znth (Zlength xs) (xs++[x]) 0=x := by
  rw [app_Znth2 0 xs [x] (Zlength xs) (le_refl _), sub_self, Znth0_cons]
theorem snoc_read {xs : List Int} {x q : Int} (hq : 0 ≤ q ∧ q < Zlength xs) :
    Znth q (xs++[x]) 0=Znth q xs 0 := ListLib.app_Znth1 0 xs [x] q hq

theorem inc_prefix {xs ys : List Int} (h : mono_inc (xs++ys)) : mono_inc xs := by
  intro p q hp hpq hq
  have hq0 : 0 ≤ q := by omega
  have hy := Zlength_nonneg ys
  have hh := h p q hp hpq (by rw [Zlength_app]; omega)
  rw [append_read xs ys p (by omega), append_read xs ys q ⟨hq0,hq⟩] at hh
  exact hh

theorem inc_snoc {xs : List Int} {x : Int} (h : mono_inc xs) (hx : ∀ y ∈ xs, y < x) : mono_inc (xs++[x]) := by
  apply (inc_pairwise _).mpr
  rw [List.pairwise_append]
  refine ⟨(inc_pairwise _).mp h, List.pairwise_singleton _ _, ?_⟩
  intro a ha b hb
  have he := List.mem_singleton.mp hb
  subst b
  exact hx a ha

theorem inc_last_bound {xs : List Int} {last q : Int} (h : mono_inc xs) (hq : 0 ≤ q ∧ q < Zlength xs)
    (he : Znth (Zlength xs-1) xs 0=last) : Znth q xs 0 ≤ last := by
  by_cases heq : q=Zlength xs-1
  · rw [heq, he]
  · have hh := h q (Zlength xs-1) hq.1 (by omega) (by omega)
    rw [he] at hh
    omega

theorem keep0_nil (a : List Int) : Keep0List a [] :=
  ⟨mono_inc_nil, fun _ h => by change 0 ≤ _ ∧ _ < 0 at h; omega,
    fun _ _ _ _ h => by change _ < (0 : Int) at h; omega⟩

theorem keep0_prefix {a pre tail : List Int} (h : Keep0List a (pre++tail)) : Keep0List a pre := by
  have ht := Zlength_nonneg tail
  refine ⟨inc_prefix h.1, ?_, ?_⟩
  · intro q hq
    have hh := h.2.1 q (by rw [Zlength_app]; omega)
    rw [append_read pre tail q hq] at hh
    exact hh
  · intro p q hp hpq hq
    have hh := h.2.2 p q hp hpq (by rw [Zlength_app]; omega)
    rw [append_read pre tail p (by omega), append_read pre tail q (by omega)] at hh
    exact hh

theorem keep1_prefix {a pre tail : List Int} {d : Int} (h : Keep1List a d (pre++tail)) : Keep1List a d pre := by
  have ht := Zlength_nonneg tail
  refine ⟨h.1, inc_prefix h.2.1, ?_, ?_⟩
  · intro q hq
    have hh := h.2.2.1 q (by rw [Zlength_app]; omega)
    rw [append_read pre tail q hq] at hh
    exact hh
  · intro p q hp hpq hq
    have hh := h.2.2.2 p q hp hpq (by rw [Zlength_app]; omega)
    rw [append_read pre tail p (by omega), append_read pre tail q (by omega)] at hh
    exact hh

theorem keep0_snoc {a s : List Int} {i : Int} (hi : 0 ≤ i ∧ i < Zlength a) (h : Keep0List a s)
    (hb : ∀ q, 0 ≤ q ∧ q < Zlength s → Znth q s 0 < i)
    (hk : ∀ q, 0 ≤ q ∧ q < Zlength s → KeyAt a (Znth q s 0) ≤ KeyAt a i) : Keep0List a (s++[i]) := by
  refine ⟨inc_snoc h.1 ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨q,hq,he⟩ := member_index hx
    simpa only [he] using hb q hq
  · intro q hq
    rw [snoc_length] at hq
    by_cases he : q=Zlength s
    · rw [he,snoc_last]; exact hi
    · rw [snoc_read (by omega)]; exact h.2.1 q (by omega)
  · intro p q hp hpq hq
    rw [snoc_length] at hq
    rw [snoc_read (q:=p) (by omega)]
    by_cases he : q=Zlength s
    · rw [he,snoc_last]; exact hk p (by omega)
    · rw [snoc_read (by omega)]; exact h.2.2 p q hp hpq (by omega)

theorem keep1_snoc {a s : List Int} {d i : Int} (hi : 0 ≤ i ∧ i < Zlength a) (hid : i ≠ d)
    (h : Keep1List a d s) (hb : ∀ q, 0 ≤ q ∧ q < Zlength s → Znth q s 0 < i)
    (hk : ∀ q, 0 ≤ q ∧ q < Zlength s → KeyShift a d (Znth q s 0) ≤ KeyShift a d i) : Keep1List a d (s++[i]) := by
  refine ⟨h.1, inc_snoc h.2.1 ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨q,hq,he⟩ := member_index hx
    simpa only [he] using hb q hq
  · intro q hq
    rw [snoc_length] at hq
    by_cases he : q=Zlength s
    · rw [he,snoc_last]; exact ⟨hi,hid⟩
    · rw [snoc_read (by omega)]; exact h.2.2.1 q (by omega)
  · intro p q hp hpq hq
    rw [snoc_length] at hq
    rw [snoc_read (q:=p) (by omega)]
    by_cases he : q=Zlength s
    · rw [he,snoc_last]; exact hk p (by omega)
    · rw [snoc_read (by omega)]; exact h.2.2.2 p q hp hpq (by omega)

theorem keep0_single {a : List Int} {i : Int} (hi : 0 ≤ i ∧ i < Zlength a) : Keep0List a [i] := by
  apply (keep0_snoc hi (keep0_nil a)) <;> intro q hq <;> change 0 ≤ q ∧ q < 0 at hq <;> omega

theorem keep1_single {a : List Int} {d i : Int} (hd : 0 ≤ d ∧ d < Zlength a)
    (hi : 0 ≤ i ∧ i < Zlength a) (hid : i ≠ d) : Keep1List a d [i] := by
  refine ⟨hd, mono_inc_single i, ?_, ?_⟩
  · intro q hq
    have he : q=0 := by change 0 ≤ q ∧ q < 1 at hq; omega
    rw [he,Znth0_cons]; exact ⟨hi,hid⟩
  · intro p q hp hpq hq
    change q < (1 : Int) at hq
    omega

theorem keep0_card_bound {a s : List Int} (h : Keep0List a s) : Zlength s ≤ Zlength a :=
  inc_range_length_bound (Zlength_nonneg a) h.1 h.2.1

theorem keep1_card_bound {a s : List Int} {d : Int} (h : Keep1List a d s) : Zlength s+1 ≤ Zlength a := by
  have hs : s.toFinset ⊆ (Finset.Ico 0 (Zlength a)).erase d := by
    intro x hx
    obtain ⟨q,hq,he⟩ := member_index (List.mem_toFinset.mp hx)
    have hb := h.2.2.1 q hq
    rw [he] at hb
    exact Finset.mem_erase.mpr ⟨hb.2, Finset.mem_Ico.mpr hb.1⟩
  have hc := Finset.card_le_card hs
  rw [List.toFinset_card_of_nodup (inc_nodup h.2.1), Finset.card_erase_of_mem (Finset.mem_Ico.mpr h.1), Int.card_Ico] at hc
  change (s.length : Int)+1 ≤ Zlength a
  have ha := h.1
  omega

end CF09P089
