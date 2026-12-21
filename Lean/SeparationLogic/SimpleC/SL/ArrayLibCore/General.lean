import SimpleC.SL.ArrayLibCore.Definitions

namespace SimpleC.SL.ArrayLibCore.ArrayLibCoreSig

open AUXLib
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.Mem
open Unifysl.LogicGenerator.demo932
open scoped SimpleC.SL.SAC

section Proofs

variable [sac : SacContext]

private theorem store_array_rec_length_proof (A : Type)
    (P : Int -> A -> SacContext.rules.expr)
    (lo hi : Int) (l : List A) :
    SacContext.rules.derivable1
      (indexed_seg SacContext.rules P lo hi l)
      (SacContext.rules.coq_prop (Int.ofNat l.length = hi - lo)) := by
  induction l generalizing lo with
  | nil =>
      simp only [indexed_seg, List.length_nil]
      intro _ hs
      change lo = hi ∧ _ at hs
      change (0 : Int) = hi - lo
      omega
  | cons a l ih =>
      simp only [indexed_seg, List.length_cons]
      intro _ hs
      rcases hs with ⟨s1, s2, _hj, _ha, htail⟩
      have hlen := ih (lo + 1) s2 htail
      change Int.ofNat l.length = hi - (lo + 1) at hlen
      change Int.ofNat l.length + 1 = hi - lo
      omega

private theorem store_array_rec_Zlength_proof (A : Type)
    (P : Int -> A -> SacContext.rules.expr)
    (lo hi : Int) (l : List A) :
    SacContext.rules.derivable1
      (indexed_seg SacContext.rules P lo hi l)
      (SacContext.rules.coq_prop (Zlength l = hi - lo)) := by
  intro state hs
  rw [Zlength_correct]
  exact store_array_rec_length_proof A P lo hi l state hs

private theorem store_array_rec_nil_proof (A : Type)
    (P : Int -> A -> SacContext.rules.expr)
    (lo : Int) (l : List A) :
    SacContext.rules.derivable1
      (indexed_seg SacContext.rules P lo lo l)
      (SacContext.rules.andp (SacContext.rules.coq_prop (l = []))
        SacContext.rules.emp) := by
  intro state hs
  have hlen := store_array_rec_length_proof A P lo lo l state hs
  cases l with
  | nil =>
      simp only [indexed_seg] at hs
      exact ⟨rfl, hs.2⟩
  | cons a l =>
      change Int.ofNat (a :: l).length = lo - lo at hlen
      simp only [List.length_cons] at hlen
      have hpos : 0 < Int.ofNat (l.length + 1) :=
        Int.natCast_pos.mpr (by omega)
      rw [hlen] at hpos
      omega

private theorem store_array_rec_valid_proof (A : Type)
    (P : Int -> A -> SacContext.rules.expr)
    (lo hi : Int) (l : List A) :
    SacContext.rules.derivable1
      (indexed_seg SacContext.rules P lo hi l)
      (SacContext.rules.coq_prop (lo <= hi)) := by
  intro state hs
  have hlen := store_array_rec_length_proof A P lo hi l state hs
  change Int.ofNat l.length = hi - lo at hlen
  change lo <= hi
  apply Int.sub_nonneg.mp
  rw [← hlen]
  exact Int.natCast_nonneg l.length

private theorem store_array_length_proof (A : Type)
    (P : Int -> A -> SacContext.rules.expr)
    (n : Int) (l : List A) :
    SacContext.rules.derivable1
      (indexed_full SacContext.rules P n l)
      (SacContext.rules.coq_prop (Int.ofNat l.length = n)) := by
  unfold indexed_full
  simpa using store_array_rec_length_proof A P 0 n l

private theorem store_array_Zlength_proof (A : Type)
    (P : Int -> A -> SacContext.rules.expr)
    (n : Int) (l : List A) :
    SacContext.rules.derivable1
      (indexed_full SacContext.rules P n l)
      (SacContext.rules.coq_prop (Zlength l = n)) := by
  rw [Zlength_correct]
  exact store_array_length_proof A P n l

private theorem store_array_valid_proof (A : Type)
    (P : Int -> A -> SacContext.rules.expr)
    (n : Int) (l : List A) :
    SacContext.rules.derivable1
      (indexed_full SacContext.rules P n l)
      (SacContext.rules.coq_prop (0 <= n)) := by
  intro state hs
  have hlen := store_array_length_proof A P n l state hs
  change Int.ofNat l.length = n at hlen
  change 0 <= n
  rw [← hlen]
  exact Int.natCast_nonneg l.length

private theorem store_array_missing_i_rec_length_proof (A : Type)
    (P : Int -> A -> SacContext.rules.expr)
    (i lo hi : Int) (l : List A) :
    SacContext.rules.derivable1
      (indexed_missing_i SacContext.rules P i lo hi l)
      (SacContext.rules.coq_prop (Int.ofNat l.length = hi - lo)) := by
  induction l generalizing i lo hi with
  | nil =>
      simp only [indexed_missing_i]
      intro _ hfalse
      exact hfalse.elim
  | cons a l ih =>
      simp only [indexed_missing_i, List.length_cons]
      intro _ hs
      rcases hs with hEq | hGt
      · have hlen := store_array_rec_length_proof A P (lo + 1) hi l
          _ hEq.2
        change Int.ofNat l.length = hi - (lo + 1) at hlen
        change Int.ofNat l.length + 1 = hi - lo
        omega
      · rcases hGt.2 with ⟨s1, s2, _hj, _ha, htail⟩
        have hlen := ih i (lo + 1) hi s2 htail
        change Int.ofNat l.length = hi - (lo + 1) at hlen
        change Int.ofNat l.length + 1 = hi - lo
        omega

private theorem store_array_missing_i_rec_Zlength_proof (A : Type)
    (P : Int -> A -> SacContext.rules.expr)
    (i lo hi : Int) (l : List A) :
    SacContext.rules.derivable1
      (indexed_missing_i SacContext.rules P i lo hi l)
      (SacContext.rules.coq_prop (Zlength l = hi - lo)) := by
  intro state hs
  rw [Zlength_correct]
  exact store_array_missing_i_rec_length_proof A P i lo hi l state hs

private theorem store_array_missing_i_rec_valid_proof (A : Type)
    (P : Int -> A -> SacContext.rules.expr)
    (i lo hi : Int) (l : List A) :
    SacContext.rules.derivable1
      (indexed_missing_i SacContext.rules P i lo hi l)
      (SacContext.rules.coq_prop (lo <= hi)) := by
  intro state hs
  have hlen := store_array_missing_i_rec_length_proof A P i lo hi l
    state hs
  change Int.ofNat l.length = hi - lo at hlen
  change lo <= hi
  apply Int.sub_nonneg.mp
  rw [← hlen]
  exact Int.natCast_nonneg l.length

private theorem store_array_missing_i_valid_proof (A : Type)
    (P : Int -> A -> SacContext.rules.expr)
    (i n : Int) (l : List A) :
    SacContext.rules.derivable1
      (indexed_missing_i SacContext.rules P i 0 n l)
      (SacContext.rules.coq_prop (0 <= n)) := by
  exact store_array_missing_i_rec_valid_proof A P i 0 n l

private theorem store_array_rec_split_to_missing_i_proof (A : Type)
    (P : Int -> A -> SacContext.rules.expr)
    (lo n m : Int) (l : List A) (a : A) (h : lo <= n ∧ n < m) :
    SacContext.rules.derivable1
      (indexed_seg SacContext.rules P lo m l)
      (SacContext.rules.sepcon (P n (Znth (n - lo) l a))
        (indexed_missing_i SacContext.rules P n lo m l)) := by
  induction l generalizing lo with
  | nil =>
      simp only [indexed_seg]
      intro _ hs
      have heq : lo = m := hs.1
      omega
  | cons b l ih =>
      simp only [indexed_seg, indexed_missing_i]
      by_cases hlt : lo < n
      · rw [Znth_cons a (n - lo) b l (by omega)]
        have heq : n - (lo + 1) = n - lo - 1 := by omega
        rw [← heq]
        refine SacContext.rules.toContext.derivable1_trans _
          (SacContext.rules.sepcon
            (P n (Znth (n - (lo + 1)) l a))
            (SacContext.rules.andp (SacContext.rules.coq_prop (n > lo))
              (SacContext.rules.sepcon (P lo b)
                (indexed_missing_i SacContext.rules P n
                  (lo + 1) m l)))) _ ?_ ?_
        · refine SacContext.rules.toContext.derivable1_trans _
            (SacContext.rules.sepcon (P lo b)
              (SacContext.rules.sepcon
                (P n (Znth (n - (lo + 1)) l a))
                (indexed_missing_i SacContext.rules P n
                  (lo + 1) m l))) _ ?_ ?_
          · exact SacContext.rules.toContext.derivable1_sepcon_mono _ _ _ _
              (SacContext.rules.toContext.derivable1_refl _)
              (ih (lo + 1) (by omega))
          · refine SacContext.rules.toContext.derivable1_trans _
              (SacContext.rules.sepcon
                (P n (Znth (n - (lo + 1)) l a))
                (SacContext.rules.sepcon (P lo b)
                  (indexed_missing_i SacContext.rules P n
                    (lo + 1) m l))) _ ?_ ?_
            · exact (Automation.logic_equiv_sepcon_swap_rule SacContext.rules
                (P lo b)
                (P n (Znth (n - (lo + 1)) l a))
                (indexed_missing_i SacContext.rules P n
                  (lo + 1) m l)).left
            · exact SacContext.rules.toContext.derivable1_sepcon_mono _ _ _ _
                (SacContext.rules.toContext.derivable1_refl _)
                (coq_prop_andp_right SacContext.rules (n > lo) _ _
                  (SacContext.rules.toContext.derivable1_refl _) hlt)
        · exact SacContext.rules.toContext.derivable1_sepcon_mono _ _ _ _
            (SacContext.rules.toContext.derivable1_refl _)
            (Automation.orp_intros_right
              (SacContext.rules.toContext.derivable1_refl _))
      · have heq : n = lo := by omega
        subst n
        have hzero : lo - lo = 0 := by omega
        rw [hzero, Znth0_cons]
        refine SacContext.rules.toContext.derivable1_trans _
          (SacContext.rules.sepcon (P lo b)
            (SacContext.rules.andp (SacContext.rules.coq_prop (lo = lo))
              (indexed_seg SacContext.rules P (lo + 1) m l)))
          _ ?_ ?_
        · exact SacContext.rules.toContext.derivable1_sepcon_mono _ _ _ _
            (SacContext.rules.toContext.derivable1_refl _)
            (coq_prop_andp_right SacContext.rules (lo = lo) _ _
              (SacContext.rules.toContext.derivable1_refl _) rfl)
        · exact SacContext.rules.toContext.derivable1_sepcon_mono _ _ _ _
            (SacContext.rules.toContext.derivable1_refl _)
            (Automation.orp_intros_left
              (SacContext.rules.toContext.derivable1_refl _))

private theorem store_array_split_to_missing_i_proof (A : Type)
    (P : Int -> A -> SacContext.rules.expr)
    (n m : Int) (l : List A) (a : A) (h : 0 <= n ∧ n < m) :
    SacContext.rules.derivable1
      (indexed_full SacContext.rules P m l)
      (SacContext.rules.sepcon (P n (Znth n l a))
        (indexed_missing_i SacContext.rules P n 0 m l)) := by
  simpa [indexed_full] using
    store_array_rec_split_to_missing_i_proof A P 0 n m l a h

private theorem store_array_missing_i_merge_to_rec_proof (A : Type)
    (P : Int -> A -> SacContext.rules.expr)
    (lo n m : Int) (a : A) (l : List A) (h : lo <= n ∧ n < m) :
    SacContext.rules.derivable1
      (SacContext.rules.sepcon (P n a)
        (indexed_missing_i SacContext.rules P n lo m l))
      (indexed_seg SacContext.rules P lo m
        (replace_Znth (n - lo) a l)) := by
  induction l generalizing lo with
  | nil =>
      simp only [indexed_missing_i]
      intro _ hs
      rcases hs with ⟨_, _, _, _, hfalse⟩
      exact hfalse.elim
  | cons b l ih =>
      simp only [indexed_missing_i]
      Split
      · rel_rw [SacContext.rules.toContext.logic_equiv_sepcon_coq_prop_andp]
        rel_rw [SacContext.rules.toContext.logic_equiv_coq_prop_andp_sepcon]
        apply coq_prop_andp_left
        intro hn
        subst n
        simp only [Int.sub_self, replace_Znth]
        exact SacContext.rules.toContext.derivable1_refl _
      · rel_rw [SacContext.rules.toContext.logic_equiv_sepcon_coq_prop_andp]
        rel_rw [SacContext.rules.toContext.logic_equiv_coq_prop_andp_sepcon]
        apply coq_prop_andp_left
        intro hgt
        rw [replace_Znth_cons (n - lo) a b l (by omega)]
        have heq : n - lo - 1 = n - (lo + 1) := by omega
        rw [heq]
        simp only [indexed_seg]
        refine SacContext.rules.toContext.derivable1_trans _
          (SacContext.rules.sepcon (P lo b)
            (SacContext.rules.sepcon (P n a)
              (indexed_missing_i SacContext.rules P n
                (lo + 1) m l))) _ ?_ ?_
        · exact (Automation.logic_equiv_sepcon_swap_rule SacContext.rules
            (P n a) (P lo b)
            (indexed_missing_i SacContext.rules P n
              (lo + 1) m l)).left
        · exact SacContext.rules.toContext.derivable1_sepcon_mono _ _ _ _
            (SacContext.rules.toContext.derivable1_refl _)
            (ih (lo + 1) (by omega))

private theorem store_array_missing_i_merge_to_array_proof (A : Type)
    (P : Int -> A -> SacContext.rules.expr)
    (n m : Int) (a : A) (l : List A) (h : 0 <= n ∧ n < m) :
    SacContext.rules.derivable1
      (SacContext.rules.sepcon (P n a)
        (indexed_missing_i SacContext.rules P n 0 m l))
      (indexed_full SacContext.rules P m (replace_Znth n a l)) := by
  simpa [indexed_full] using
    store_array_missing_i_merge_to_rec_proof A P 0 n m a l h

end Proofs

theorem store_array_rec_length (CRules : SeparationLogicSig) (A : Type)
    (P : Int -> A -> CRules.expr) (lo hi : Int) (l : List A) :
    CRules.derivable1 (indexed_seg CRules P lo hi l)
      (CRules.coq_prop (Int.ofNat l.length = hi - lo)) := by
  letI : SacContext := ⟨CRules⟩
  exact store_array_rec_length_proof A P lo hi l

theorem store_array_rec_Zlength (CRules : SeparationLogicSig) (A : Type)
    (P : Int -> A -> CRules.expr) (lo hi : Int) (l : List A) :
    CRules.derivable1 (indexed_seg CRules P lo hi l)
      (CRules.coq_prop (Zlength l = hi - lo)) := by
  letI : SacContext := ⟨CRules⟩
  exact store_array_rec_Zlength_proof A P lo hi l

theorem store_array_rec_nil (CRules : SeparationLogicSig) (A : Type)
    (P : Int -> A -> CRules.expr) (lo : Int) (l : List A) :
    CRules.derivable1 (indexed_seg CRules P lo lo l)
      (CRules.andp (CRules.coq_prop (l = [])) CRules.emp) := by
  letI : SacContext := ⟨CRules⟩
  exact store_array_rec_nil_proof A P lo l

theorem store_array_rec_valid (CRules : SeparationLogicSig) (A : Type)
    (P : Int -> A -> CRules.expr) (lo hi : Int) (l : List A) :
    CRules.derivable1 (indexed_seg CRules P lo hi l)
      (CRules.coq_prop (lo <= hi)) := by
  letI : SacContext := ⟨CRules⟩
  exact store_array_rec_valid_proof A P lo hi l

theorem store_array_length (CRules : SeparationLogicSig) (A : Type)
    (P : Int -> A -> CRules.expr) (n : Int) (l : List A) :
    CRules.derivable1 (indexed_full CRules P n l)
      (CRules.coq_prop (Int.ofNat l.length = n)) := by
  letI : SacContext := ⟨CRules⟩
  exact store_array_length_proof A P n l

theorem store_array_Zlength (CRules : SeparationLogicSig) (A : Type)
    (P : Int -> A -> CRules.expr) (n : Int) (l : List A) :
    CRules.derivable1 (indexed_full CRules P n l)
      (CRules.coq_prop (Zlength l = n)) := by
  letI : SacContext := ⟨CRules⟩
  exact store_array_Zlength_proof A P n l

theorem store_array_valid (CRules : SeparationLogicSig) (A : Type)
    (P : Int -> A -> CRules.expr) (n : Int) (l : List A) :
    CRules.derivable1 (indexed_full CRules P n l)
      (CRules.coq_prop (0 <= n)) := by
  letI : SacContext := ⟨CRules⟩
  exact store_array_valid_proof A P n l

theorem store_array_missing_i_rec_length (CRules : SeparationLogicSig) (A : Type)
    (P : Int -> A -> CRules.expr)
    (i lo hi : Int) (l : List A) :
    CRules.derivable1 (indexed_missing_i CRules P i lo hi l)
      (CRules.coq_prop (Int.ofNat l.length = hi - lo)) := by
  letI : SacContext := ⟨CRules⟩
  exact store_array_missing_i_rec_length_proof A P i lo hi l

theorem store_array_missing_i_rec_Zlength (CRules : SeparationLogicSig) (A : Type)
    (P : Int -> A -> CRules.expr)
    (i lo hi : Int) (l : List A) :
    CRules.derivable1 (indexed_missing_i CRules P i lo hi l)
      (CRules.coq_prop (Zlength l = hi - lo)) := by
  letI : SacContext := ⟨CRules⟩
  exact store_array_missing_i_rec_Zlength_proof A P i lo hi l

theorem store_array_missing_i_rec_valid (CRules : SeparationLogicSig) (A : Type)
    (P : Int -> A -> CRules.expr)
    (i lo hi : Int) (l : List A) :
    CRules.derivable1 (indexed_missing_i CRules P i lo hi l)
      (CRules.coq_prop (lo <= hi)) := by
  letI : SacContext := ⟨CRules⟩
  exact store_array_missing_i_rec_valid_proof A P i lo hi l

theorem store_array_missing_i_valid (CRules : SeparationLogicSig) (A : Type)
    (P : Int -> A -> CRules.expr)
    (i n : Int) (l : List A) :
    CRules.derivable1 (indexed_missing_i CRules P i 0 n l)
      (CRules.coq_prop (0 <= n)) := by
  letI : SacContext := ⟨CRules⟩
  exact store_array_missing_i_valid_proof A P i n l

theorem store_array_rec_split_to_missing_i (CRules : SeparationLogicSig) (A : Type)
    (P : Int -> A -> CRules.expr)
    (lo n m : Int) (l : List A) (a : A) (h : lo <= n ∧ n < m) :
    CRules.derivable1 (indexed_seg CRules P lo m l)
      (CRules.sepcon (P n (Znth (n - lo) l a))
        (indexed_missing_i CRules P n lo m l)) := by
  letI : SacContext := ⟨CRules⟩
  exact store_array_rec_split_to_missing_i_proof A P lo n m l a h

theorem store_array_split_to_missing_i (CRules : SeparationLogicSig) (A : Type)
    (P : Int -> A -> CRules.expr)
    (n m : Int) (l : List A) (a : A) (h : 0 <= n ∧ n < m) :
    CRules.derivable1 (indexed_full CRules P m l)
      (CRules.sepcon (P n (Znth n l a))
        (indexed_missing_i CRules P n 0 m l)) := by
  letI : SacContext := ⟨CRules⟩
  exact store_array_split_to_missing_i_proof A P n m l a h

theorem store_array_missing_i_merge_to_rec (CRules : SeparationLogicSig) (A : Type)
    (P : Int -> A -> CRules.expr)
    (lo n m : Int) (a : A) (l : List A) (h : lo <= n ∧ n < m) :
    CRules.derivable1
      (CRules.sepcon (P n a)
        (indexed_missing_i CRules P n lo m l))
      (indexed_seg CRules P lo m (replace_Znth (n - lo) a l)) := by
  letI : SacContext := ⟨CRules⟩
  exact store_array_missing_i_merge_to_rec_proof A P lo n m a l h

theorem store_array_missing_i_merge_to_array (CRules : SeparationLogicSig) (A : Type)
    (P : Int -> A -> CRules.expr)
    (n m : Int) (a : A) (l : List A) (h : 0 <= n ∧ n < m) :
    CRules.derivable1
      (CRules.sepcon (P n a)
        (indexed_missing_i CRules P n 0 m l))
      (indexed_full CRules P m (replace_Znth n a l)) := by
  letI : SacContext := ⟨CRules⟩
  exact store_array_missing_i_merge_to_array_proof A P n m a l h

end SimpleC.SL.ArrayLibCore.ArrayLibCoreSig
