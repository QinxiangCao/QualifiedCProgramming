import AUXLib.ListLib.NPerm

namespace AUXLib.CoqList

universe u

/-- Coq Lists.List.nodup retains the last occurrence of each element. -/
def nodup ⦃A : Type u⦄ (eq_dec : DecidableEq A) : List A -> List A
  | [] => []
  | x :: xs => if x ∈ xs then nodup eq_dec xs else x :: nodup eq_dec xs

theorem nodup_In ⦃A : Type u⦄ (eq_dec : DecidableEq A) (l : List A) (x : A) :
    x ∈ nodup eq_dec l ↔ x ∈ l := by
  induction l with
  | nil => simp [nodup]
  | cons y ys ih =>
      by_cases h : y ∈ ys
      · simp only [nodup, if_pos h, ih, List.mem_cons]
        constructor
        · exact Or.inr
        · rintro (rfl | hx) <;> assumption
      · simp [nodup, h, ih]

theorem NoDup_nodup ⦃A : Type u⦄ (eq_dec : DecidableEq A) (l : List A) :
    (nodup eq_dec l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
      by_cases h : x ∈ xs
      · simpa [nodup, h] using ih
      · simpa [nodup, h, List.nodup_cons, nodup_In] using ih

theorem nodup_fixed_point ⦃A : Type u⦄ (eq_dec : DecidableEq A) ⦃l : List A⦄
    (h : l.Nodup) : nodup eq_dec l = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      obtain ⟨hn, ht⟩ := List.nodup_cons.mp h
      simp [nodup, hn, ih ht]

abbrev remove ⦃A : Type u⦄ (eq_dec : DecidableEq A) (x : A) (l : List A) : List A :=
  @AUXLib.remove_eqdec A eq_dec x l

theorem in_remove ⦃A : Type u⦄ (eq_dec : DecidableEq A) (l : List A) (x y : A) :
    x ∈ remove eq_dec y l → x ∈ l ∧ x ≠ y := by
  induction l with
  | nil => simp [remove, remove_eqdec]
  | cons z zs ih =>
      by_cases h : y = z
      · subst z
        simpa [remove, remove_eqdec] using
          (fun hy => ⟨Or.inr (ih hy).1, (ih hy).2⟩)
      · simp only [remove, remove_eqdec, if_neg h, List.mem_cons]
        rintro (rfl | hy)
        · exact ⟨Or.inl rfl, Ne.symm h⟩
        · exact ⟨Or.inr (ih hy).1, (ih hy).2⟩

theorem notin_remove ⦃A : Type u⦄ (eq_dec : DecidableEq A) (l : List A) (x : A)
    (h : x ∉ l) : remove eq_dec x l = l := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
      have hxy : x ≠ y := fun e => h (by simp [e])
      have ht : x ∉ ys := fun hx => h (List.mem_cons_of_mem y hx)
      simp [remove, remove_eqdec, hxy, ih ht]

end AUXLib.CoqList
