import SimpleC.SL.ArrayLibCore.SplitMerge

namespace SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib

open AUXLib SimpleC.SL.CommonAssertion SimpleC.SL.CommonAssertion.DerivedPredSig

variable {Arch : SimpleC.SL.CArch.CArchSig} {Endian : SimpleC.SL.CArch.CEndianSig}
variable {CRules : SeparationLogicSig}
variable {DePredSig : DerivedPredSig Arch Endian CRules}
variable {SLibSig : SimpleC.SL.StoreAux.StoreLibSig Arch Endian CRules DePredSig}

private theorem indexed_snoc {A : Type} (P : Int → A → CRules.expr)
    (lo hi : Int) (l : List A) (a : A) (hlen : Zlength l = hi - lo) :
    CRules.derivable1
      (CRules.sepcon (indexed_seg CRules P lo hi l) (P hi a))
      (indexed_seg CRules P lo (hi + 1) (l ++ [a])) := by
  induction l generalizing lo with
  | nil =>
      have heq : hi = lo := by simp [Zlength] at hlen; omega
      subst hi
      simp only [List.nil_append, indexed_seg]
      refine CRules.toContext.derivable1_trans _ (CRules.sepcon CRules.emp (P lo a)) _ ?_ ?_
      · exact CRules.toContext.derivable1_sepcon_mono _ _ _ _
          (by intro st h; exact h.2) (CRules.toContext.derivable1_refl _)
      · refine CRules.toContext.derivable1_trans _ (P lo a) _ ?_ ?_
        · exact CRules.toContext.derivable1_trans _ _ _
            (CRules.toContext.derivable1_sepcon_comm _ _)
            (CRules.toContext.derivable1_sepcon_emp_l _)
        · refine CRules.toContext.derivable1_trans _ _ _
            (CRules.toContext.derivable1_sepcon_emp_r _) ?_
          exact CRules.toContext.derivable1_sepcon_mono _ _ _ _
            (CRules.toContext.derivable1_refl _) (by intro st h; exact ⟨True.intro, h⟩)
  | cons b l ih =>
      have htail : Zlength l = hi - (lo + 1) := by
        simp only [Zlength_cons] at hlen
        omega
      simp only [List.cons_append, indexed_seg]
      exact CRules.toContext.derivable1_trans _ _ _
        (CRules.toContext.logic_equiv_sepcon_assoc _ _ _).right
        (CRules.toContext.derivable1_sepcon_mono _ _ _ _
          (CRules.toContext.derivable1_refl _) (ih (lo + 1) htail))

theorem full_snoc (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x n : Int) (l : List EC.A) (a : EC.A) (_hn : 0 ≤ n)
    (hlen : Zlength l = n) :
    CRules.derivable1 (CRules.sepcon (full EC x n l) (EC.cell (x + n * EC.sizeA) a))
      (full EC x (n + 1) (l ++ [a])) := by
  exact indexed_snoc (at_ EC x) 0 n l a (by simpa using hlen)

private theorem indexed_missing_replace {A : Type} (P : Int → A → CRules.expr)
    (i lo hi : Int) (l : List A) (a : A) (hlo : lo ≤ i) :
    CRules.derivable1 (indexed_missing_i CRules P i lo hi l)
      (indexed_missing_i CRules P i lo hi (replace_Znth (i - lo) a l)) := by
  induction l generalizing lo with
  | nil =>
      intro st h
      exact h.elim
  | cons b l ih =>
      by_cases heq : i = lo
      · subst i
        simp only [Int.sub_self, replace_Znth, indexed_missing_i]
        intro st h
        rcases h with h | h
        · exact Or.inl ⟨rfl, h.2⟩
        · have hgt : lo > lo := h.1
          omega
      · have hgt : 0 < i - lo := by omega
        rw [replace_Znth_cons (i - lo) a b l hgt]
        have hindex : i - lo - 1 = i - (lo + 1) := by omega
        rw [hindex]
        simp only [indexed_missing_i]
        intro st h
        rcases h with h | h
        · exact (heq h.1).elim
        · exact Or.inr ⟨h.1,
            CRules.toContext.derivable1_sepcon_mono _ _ _ _
              (CRules.toContext.derivable1_refl _)
              (ih (lo + 1) (by omega)) st h.2⟩

theorem missing_i_replace_same
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x i lo hi : Int) (l : List EC.A) (a : EC.A)
    (hrange : lo ≤ i ∧ i < hi) (_hlen : Zlength l = hi - lo) :
    CRules.derivable1 (missing_i EC x i lo hi l)
      (missing_i EC x i lo hi (replace_Znth (i - lo) a l)) :=
  indexed_missing_replace (at_ EC x) i lo hi l a hrange.1

end SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib

namespace SimpleC.SL.ArrayLibCore.ArrayLibCoreSig
open AUXLib SimpleC.SL.CommonAssertion SimpleC.SL.CommonAssertion.DerivedPredSig

theorem indexed_missing_i_merge_to_full (R : SeparationLogicSig) (A : Type)
    (P : Int → A → R.expr) (i n : Int) (a : A) (l : List A)
    (h : 0 ≤ i ∧ i < n) :
    R.derivable1 (R.sepcon (P i a) (indexed_missing_i R P i 0 n l))
      (indexed_full R P n (replace_Znth i a l)) :=
  store_array_missing_i_merge_to_array R A P i n a l h

end SimpleC.SL.ArrayLibCore.ArrayLibCoreSig
