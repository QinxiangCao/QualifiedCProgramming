import SimpleC.SL.ArrayLibCore.General

namespace SimpleC.SL.ArrayLibCore.ArrayLibCoreSig

open AUXLib SimpleC.SL.CommonAssertion SimpleC.SL.CommonAssertion.DerivedPredSig

variable (R : SeparationLogicSig)

section IndexedOperations
variable {A : Type} (P : Int → A → R.expr)

theorem indexed_seg_empty (lo hi : Int) :
    indexed_seg R P lo hi [] = R.andp (R.coq_prop (lo = hi)) R.emp := rfl

theorem indexed_seg_unfold (lo hi : Int) (a : A) (l : List A) :
    indexed_seg R P lo hi (a :: l) =
      R.sepcon (P lo a) (indexed_seg R P (lo + 1) hi l) := rfl

theorem indexed_seg_empty_intro (lo : Int) :
    R.derivable1 R.emp (indexed_seg R P lo lo []) := by
  intro st h
  exact ⟨rfl, h⟩

theorem indexed_seg_merge (lo mid hi : Int) (left right : List A) :
    R.derivable1
      (R.sepcon (indexed_seg R P lo mid left) (indexed_seg R P mid hi right))
      (indexed_seg R P lo hi (left ++ right)) := by
  induction left generalizing lo with
  | nil =>
      intro st h
      rcases h with ⟨s1, s2, hj, hleft, hright⟩
      have heq : lo = mid := hleft.1
      subst mid
      exact R.toContext.derivable1_sepcon_emp_l _ st
        (R.toContext.derivable1_sepcon_comm _ _ st
          ⟨s1, s2, hj, hleft.2, hright⟩)
  | cons a left ih =>
      simp only [List.cons_append, indexed_seg]
      exact R.toContext.derivable1_trans _ _ _
        (R.toContext.logic_equiv_sepcon_assoc _ _ _).right
        (R.toContext.derivable1_sepcon_mono _ _ _ _
          (R.toContext.derivable1_refl _) (ih (lo + 1)))

theorem indexed_seg_append (lo hi : Int) (l : List A) (a : A) :
    R.derivable1 (R.sepcon (indexed_seg R P lo hi l) (P hi a))
      (indexed_seg R P lo (hi + 1) (l ++ [a])) := by
  have hsingle : R.derivable1 (P hi a) (indexed_seg R P hi (hi + 1) [a]) :=
    R.toContext.derivable1_trans _ _ _ (R.toContext.derivable1_sepcon_emp_r _)
      (R.toContext.derivable1_sepcon_mono _ _ _ _
        (R.toContext.derivable1_refl _) (indexed_seg_empty_intro R P (hi + 1)))
  exact R.toContext.derivable1_trans _ _ _
    (R.toContext.derivable1_sepcon_mono _ _ _ _
      (R.toContext.derivable1_refl _) hsingle)
    (indexed_seg_merge R P lo hi (hi + 1) l [a])

theorem indexed_seg_decompose («prefix» : List A) (a : A) (suffix : List A)
    (lo hi : Int) :
    R.derivable1 (indexed_seg R P lo hi («prefix» ++ a :: suffix))
      (R.sepcon
        (R.sepcon (indexed_seg R P lo (lo + Zlength «prefix») «prefix»)
          (P (lo + Zlength «prefix») a))
        (indexed_seg R P (lo + Zlength «prefix» + 1) hi suffix)) := by
  induction «prefix» generalizing lo with
  | nil =>
      simp only [List.nil_append, Zlength_nil, Int.add_zero, indexed_seg]
      have hhead : R.derivable1 (P lo a)
          (R.sepcon (R.andp (R.coq_prop (lo = lo)) R.emp) (P lo a)) :=
        R.toContext.derivable1_trans _ _ _
          (R.toContext.derivable1_sepcon_emp_r _)
          (R.toContext.derivable1_trans _ _ _
            (R.toContext.derivable1_sepcon_comm _ _)
            (R.toContext.derivable1_sepcon_mono _ _ _ _
              (indexed_seg_empty_intro R P lo) (R.toContext.derivable1_refl _)))
      simpa only [eq_self] using R.toContext.derivable1_sepcon_mono _ _ _ _ hhead
        (R.toContext.derivable1_refl (indexed_seg R P (lo + 1) hi suffix))
  | cons v «prefix» ih =>
      simp only [List.cons_append, Zlength_cons, indexed_seg]
      have heq : lo + (Zlength «prefix» + 1) = lo + 1 + Zlength «prefix» := by omega
      rw [heq]
      refine R.toContext.derivable1_trans _ _ _
        (R.toContext.derivable1_sepcon_mono _ _ _ _
          (R.toContext.derivable1_refl _) (ih (lo + 1))) ?_
      exact R.toContext.derivable1_trans _ _ _
        (R.toContext.logic_equiv_sepcon_assoc _ _ _).left
        (R.toContext.derivable1_sepcon_mono _ _ _ _
          (R.toContext.logic_equiv_sepcon_assoc _ _ _).left
          (R.toContext.derivable1_refl _))

theorem indexed_seg_compose («prefix» : List A) (a : A) (suffix : List A)
    (lo hi : Int) :
    R.derivable1
      (R.sepcon
        (R.sepcon (indexed_seg R P lo (lo + Zlength «prefix») «prefix»)
          (P (lo + Zlength «prefix») a))
        (indexed_seg R P (lo + Zlength «prefix» + 1) hi suffix))
      (indexed_seg R P lo hi («prefix» ++ a :: suffix)) := by
  have h := R.toContext.derivable1_trans _ _ _
    (R.toContext.derivable1_sepcon_mono _ _ _ _
      (indexed_seg_append R P lo (lo + Zlength «prefix») «prefix» a)
      (R.toContext.derivable1_refl _))
    (indexed_seg_merge R P lo (lo + Zlength «prefix» + 1) hi («prefix» ++ [a]) suffix)
  simpa only [List.append_assoc, List.singleton_append] using h

theorem indexed_seg_reindex (Q : Int → A → R.expr)
    (shift lo hi : Int) (l : List A)
    (hcell : ∀ i a, P i a = Q (i - shift) a) :
    R.derivable1 (indexed_seg R P lo hi l)
      (indexed_seg R Q (lo - shift) (hi - shift) l) := by
  induction l generalizing lo with
  | nil =>
      intro st h
      have heq : lo = hi := h.1
      exact ⟨by change lo - shift = hi - shift; omega, h.2⟩
  | cons a l ih =>
      simp only [indexed_seg, hcell]
      have hindex : lo + 1 - shift = lo - shift + 1 := by omega
      have htail := ih (lo + 1)
      rw [hindex] at htail
      exact R.toContext.derivable1_sepcon_mono _ _ _ _
        (R.toContext.derivable1_refl _) htail

theorem indexed_seg_split
    (lo mid hi : Int) (l : List A)
    (h : lo <= mid ∧ mid <= hi) :
    R.derivable1 (indexed_seg R P lo hi l)
      (R.sepcon
        (indexed_seg R P lo mid (sublist 0 (mid - lo) l))
        (indexed_seg R P mid hi (sublist (mid - lo) (hi - lo) l))) := by
  letI : SacContext := ⟨R⟩
  induction l generalizing lo mid hi with
  | nil =>
      rw [Zsublist_of_nil, Zsublist_of_nil]
      simp only [indexed_seg]
      apply coq_prop_andp_left
      intro hEnd
      have hMid : mid = lo := by omega
      have hHi : hi = mid := by omega
      have hLeft : R.derivable1 R.emp
          (R.andp (R.coq_prop (lo = mid)) R.emp) :=
        coq_prop_andp_right R (lo = mid) _ R.emp
          (R.toContext.derivable1_refl _) hMid.symm
      have hRight : R.derivable1 R.emp
          (R.andp (R.coq_prop (mid = hi)) R.emp) :=
        coq_prop_andp_right R (mid = hi) _ R.emp
          (R.toContext.derivable1_refl _) hHi.symm
      exact R.toContext.derivable1_trans _ _ _
        (R.toContext.derivable1_sepcon_emp_r R.emp)
        (R.toContext.derivable1_sepcon_mono _ _ _ _ hLeft hRight)
  | cons a l ih =>
      simp only [indexed_seg]
      refine R.toContext.derivable1_trans _
        (R.andp
          (R.coq_prop (Int.ofNat l.length = hi - (lo + 1)))
          (R.sepcon (P lo a) (indexed_seg R P (lo + 1) hi l)))
        _ ?_ ?_
      · intro state hs
        rcases hs with ⟨s1, s2, hj, hHead, hTail⟩
        exact ⟨store_array_rec_length R A P (lo + 1) hi l s2 hTail,
          ⟨s1, s2, hj, hHead, hTail⟩⟩
      · apply coq_prop_andp_left
        intro hlen
        have hlenNonneg : 0 <= Int.ofNat l.length := Int.natCast_nonneg _
        by_cases hmid : mid < lo + 1
        · have hEq : mid = lo := by omega
          subst mid
          rw [show lo - lo = 0 by omega]
          rw [Zsublist_nil (a :: l) 0 0 (by omega)]
          rw [sublist_cons1 (hi - lo) a l (by omega)]
          simp only [indexed_seg]
          rw [sublist_self l (hi - lo - 1) (by
            rw [Zlength_correct]
            omega)]
          have hEmpty1 : R.derivable1 R.emp
              (R.andp (R.coq_prop True) R.emp) :=
            coq_prop_andp_right R True R.emp R.emp
              (R.toContext.derivable1_refl _) trivial
          have hPre : R.derivable1
              (R.sepcon (P lo a)
                (indexed_seg R P (lo + 1) hi l))
              (R.sepcon R.emp
                (R.sepcon (P lo a)
                  (indexed_seg R P (lo + 1) hi l))) :=
            R.toContext.derivable1_trans _ _ _
              (R.toContext.derivable1_sepcon_emp_r _)
              (R.toContext.logic_equiv_sepcon_comm _ _).left
          exact R.toContext.derivable1_trans _ _ _
            hPre
            (R.toContext.derivable1_sepcon_mono _ _ _ _ hEmpty1
              (R.toContext.derivable1_refl _))
        · rw [sublist_cons1 (mid - lo) a l (by omega)]
          rw [sublist_cons2 (mid - lo) (hi - lo) a l (by omega) (by
            rw [Zlength_cons, Zlength_correct]
            omega)]
          rw [show mid - lo - 1 = mid - (lo + 1) by omega]
          rw [show hi - lo - 1 = hi - (lo + 1) by omega]
          simp only [indexed_seg]
          sep_apply (ih (lo := lo + 1) (mid := mid) (hi := hi) (by omega))
          exact R.toContext.derivable1_trans _ _ _
            (R.toContext.logic_equiv_sepcon_comm _ _).left
            (R.toContext.logic_equiv_sepcon_assoc _ _ _).left

end IndexedOperations

section IndexedUndefOperations
variable (P : Int → R.expr)

theorem indexed_undef_seg_empty (lo hi : Int) :
    indexed_undef_seg R P lo hi 0 = R.andp (R.coq_prop (lo = hi)) R.emp := rfl

theorem indexed_undef_seg_unfold (lo hi : Int) (n : Nat) :
    indexed_undef_seg R P lo hi (n + 1) =
      R.sepcon (P lo) (indexed_undef_seg R P (lo + 1) hi n) := rfl

theorem indexed_undef_full_unfold (n : Int) (hn : 0 < n) :
    R.logic_equiv (indexed_undef_full R P n)
      (R.sepcon (P 0) (indexed_undef_seg R P 1 n (n - 1).toNat)) := by
  have hcount : n.toNat = (n - 1).toNat + 1 := by omega
  simp only [indexed_undef_full, hcount, indexed_undef_seg, Int.zero_add]
  exact R.toContext.logic_equiv_refl _

theorem indexed_undef_seg_reindex (Q : Int → R.expr)
    (shift lo hi : Int) (n : Nat)
    (hcell : ∀ i, P i = Q (i - shift)) :
    R.derivable1 (indexed_undef_seg R P lo hi n)
      (indexed_undef_seg R Q (lo - shift) (hi - shift) n) := by
  induction n generalizing lo with
  | zero =>
      intro st h
      have heq : lo = hi := h.1
      exact ⟨by change lo - shift = hi - shift; omega, h.2⟩
  | succ n ih =>
      simp only [indexed_undef_seg, hcell]
      have hindex : lo + 1 - shift = lo - shift + 1 := by omega
      have htail := ih (lo + 1)
      rw [hindex] at htail
      exact R.toContext.derivable1_sepcon_mono _ _ _ _
        (R.toContext.derivable1_refl _) htail

end IndexedUndefOperations

end SimpleC.SL.ArrayLibCore.ArrayLibCoreSig
