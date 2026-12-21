import SimpleC.SL.ArrayLibCore.General
import SimpleC.SL.CommonAssertion.Automation

namespace SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib

open AUXLib
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.Mem
open Unifysl.LogicGenerator.demo932

variable {Arch : SimpleC.SL.CArch.CArchSig}
variable {Endian : SimpleC.SL.CArch.CEndianSig}
variable {CRules : SeparationLogicSig}
variable {DePredSig : DerivedPredSig Arch Endian CRules}
variable {SLibSig : SimpleC.SL.StoreAux.StoreLibSig Arch Endian CRules DePredSig}

private theorem emp_to_array_tail (CRules : SeparationLogicSig) :
    CRules.derivable1 CRules.emp
      (CRules.andp (CRules.coq_prop True) CRules.emp) := by
  intro _ hs
  exact ⟨trivial, hs⟩

private theorem singleton_tail (CRules : SeparationLogicSig) (P : CRules.expr) :
    CRules.derivable1 P
      (CRules.sepcon P
        (CRules.andp (CRules.coq_prop True) CRules.emp)) :=
  CRules.toContext.derivable1_trans _ _ _
    (CRules.toContext.derivable1_sepcon_emp_r P)
    (CRules.toContext.derivable1_sepcon_mono _ _ _ _
      (CRules.toContext.derivable1_refl P) (emp_to_array_tail CRules))

private theorem exists_singleton_tail (CRules : SeparationLogicSig)
    {A : Type} (storeA : A -> CRules.expr) (a : A) :
    CRules.derivable1 (storeA a)
      (CRules.sepcon (CRules.exp A storeA)
        (CRules.andp (CRules.coq_prop True) CRules.emp)) :=
  CRules.toContext.derivable1_trans _ _ _
    (CRules.toContext.derivable1_sepcon_emp_r (storeA a))
    (CRules.toContext.derivable1_sepcon_mono _ _ _ _
      (Automation.exp_right_rule a (CRules.toContext.derivable1_refl _))
      (emp_to_array_tail CRules))

private theorem emp_to_undef_tail (CRules : SeparationLogicSig) :
    CRules.derivable1 CRules.emp
      (CRules.andp (CRules.coq_prop True) CRules.emp) := by
  intro _ hs
  exact ⟨trivial, hs⟩

private theorem undef_singleton_tail (CRules : SeparationLogicSig)
    (P : CRules.expr) :
    CRules.derivable1 P
      (CRules.sepcon P (CRules.andp (CRules.coq_prop True) CRules.emp)) :=
  CRules.toContext.derivable1_trans _ _ _
    (CRules.toContext.derivable1_sepcon_emp_r P)
    (CRules.toContext.derivable1_sepcon_mono _ _ _ _
      (CRules.toContext.derivable1_refl P) (emp_to_undef_tail CRules))

private theorem exists_undef_singleton_tail (CRules : SeparationLogicSig)
    {A : Type} (storeA : A -> CRules.expr) (a : A) :
    CRules.derivable1 (storeA a)
      (CRules.sepcon (CRules.exp A storeA)
        (CRules.andp (CRules.coq_prop True) CRules.emp)) :=
  CRules.toContext.derivable1_trans _ _ _
    (CRules.toContext.derivable1_sepcon_emp_r (storeA a))
    (CRules.toContext.derivable1_sepcon_mono _ _ _ _
      (Automation.exp_right_rule a (CRules.toContext.derivable1_refl _))
      (emp_to_undef_tail CRules))

theorem at_addr (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (base i : Int) (a : EC.A) :
    CRules.logic_equiv (at_ EC base i a) (EC.cell (base + i * EC.sizeA) a) :=
  CRules.toContext.logic_equiv_refl _

theorem undef_at_addr (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (base i : Int) :
    CRules.logic_equiv (undef_at EC base i) (EC.undef_cell (base + i * EC.sizeA)) :=
  CRules.toContext.logic_equiv_refl _

theorem at_zero (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (base : Int) (a : EC.A) :
    CRules.logic_equiv (at_ EC base 0 a) (EC.cell base a) := by
  simp only [at_, index_addr, Int.zero_mul, Int.add_zero]
  exact CRules.toContext.logic_equiv_refl _

theorem undef_at_zero (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (base : Int) :
    CRules.logic_equiv (undef_at EC base 0) (EC.undef_cell base) := by
  simp only [undef_at, index_addr, Int.zero_mul, Int.add_zero]
  exact CRules.toContext.logic_equiv_refl _

theorem at_shift (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (base n i : Int) (a : EC.A) :
    CRules.logic_equiv (at_ EC (base + n * EC.sizeA) i a)
      (at_ EC base (n + i) a) := by
  have haddr : base + n * EC.sizeA + i * EC.sizeA =
      base + (n + i) * EC.sizeA := by
    rw [Int.add_mul, Int.add_assoc]
  simp only [at_, index_addr, haddr]
  exact CRules.toContext.logic_equiv_refl _

theorem undef_at_shift (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (base n i : Int) :
    CRules.logic_equiv (undef_at EC (base + n * EC.sizeA) i)
      (undef_at EC base (n + i)) := by
  have haddr : base + n * EC.sizeA + i * EC.sizeA =
      base + (n + i) * EC.sizeA := by
    rw [Int.add_mul, Int.add_assoc]
  simp only [undef_at, index_addr, haddr]
  exact CRules.toContext.logic_equiv_refl _

theorem mixed_at_to_undef_at
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) (x lo : Int)
    (a : Option EC.A) :
    CRules.derivable1 (mixed_at EC x lo a) (EC.undef_cell (x + lo * EC.sizeA)) := by
  cases a with
  | none => exact CRules.toContext.derivable1_refl _
  | some value => exact EC.cell_to_undef (index_addr EC x lo) value

theorem mixed_at_shift
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) (x n lo : Int)
    (a : Option EC.A) :
    CRules.logic_equiv
      (mixed_at EC (x + n * EC.sizeA) lo a)
      (mixed_at EC x (lo + n) a) := by
  cases a with
  | none => simpa only [Int.add_comm] using undef_at_shift EC x n lo
  | some value => simpa only [Int.add_comm] using at_shift EC x n lo value

theorem seg_length (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo hi : Int) (l : List EC.A) :
    CRules.derivable1 (seg EC x lo hi l)
      (CRules.coq_prop (Int.ofNat l.length = hi - lo)) := by
  simpa [seg] using
    store_array_rec_length CRules EC.A (at_ EC x)  lo hi l

theorem seg_Zlength (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo hi : Int) (l : List EC.A) :
    CRules.derivable1 (seg EC x lo hi l)
      (CRules.coq_prop (Zlength l = hi - lo)) := by
  simpa [seg] using
    store_array_rec_Zlength CRules EC.A (at_ EC x)  lo hi l

theorem seg_nil (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo : Int) (l : List EC.A) :
    CRules.derivable1 (seg EC x lo lo l)
      (CRules.andp (CRules.coq_prop (l = [])) CRules.emp) := by
  simpa [seg] using store_array_rec_nil CRules EC.A (at_ EC x)  lo l

theorem seg_single (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo : Int) (a : EC.A) :
    CRules.derivable1 (EC.cell (x + lo * EC.sizeA) a) (seg EC x lo (lo + 1) [a]) := by
  simpa [seg, indexed_seg] using singleton_tail CRules (at_ EC x lo a)

theorem mixed_seg_single (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo : Int) (a : Option EC.A) :
    CRules.derivable1 (mixed_at EC x lo a)
      (mixed_seg EC x lo (lo + 1) [a]) := by
  simpa [mixed_seg, indexed_seg] using
    singleton_tail CRules (mixed_at EC x lo a)

theorem undef_seg_single (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo : Int) :
    CRules.derivable1 (EC.undef_cell (x + lo * EC.sizeA)) (undef_seg EC x lo (lo + 1)) := by
  have hcount : (lo + 1 - lo).toNat = 1 := by omega
  simp only [undef_seg, hcount, indexed_undef_seg]
  exact undef_singleton_tail CRules (undef_at EC x lo)

theorem seg_shape_single (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo : Int) (a : EC.A) :
    CRules.derivable1 (EC.cell (x + lo * EC.sizeA) a) (seg_shape EC x lo (lo + 1)) := by
  have hcount : (lo + 1 - lo).toNat = 1 := by omega
  simp only [seg_shape, hcount, indexed_undef_seg]
  exact exists_undef_singleton_tail CRules (fun value => at_ EC x lo value) a

theorem full_length (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x n : Int) (l : List EC.A) :
    CRules.derivable1 (full EC x n l)
      (CRules.coq_prop (Int.ofNat l.length = n)) := by
  simpa [full] using store_array_length CRules EC.A (at_ EC x)  n l

theorem full_Zlength (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x n : Int) (l : List EC.A) :
    CRules.derivable1 (full EC x n l)
      (CRules.coq_prop (Zlength l = n)) := by
  simpa [full] using store_array_Zlength CRules EC.A (at_ EC x)  n l

theorem mixed_seg_length (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo hi : Int) (l : List (Option EC.A)) :
    CRules.derivable1 (mixed_seg EC x lo hi l)
      (CRules.coq_prop (Int.ofNat l.length = hi - lo)) := by
  simpa [mixed_seg] using
    store_array_rec_length CRules (Option EC.A) (mixed_at EC x)  lo hi l

theorem mixed_seg_Zlength (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo hi : Int) (l : List (Option EC.A)) :
    CRules.derivable1 (mixed_seg EC x lo hi l)
      (CRules.coq_prop (Zlength l = hi - lo)) := by
  simpa [mixed_seg] using
    store_array_rec_Zlength CRules (Option EC.A) (mixed_at EC x)  lo hi l

theorem mixed_seg_nil (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo : Int) (l : List (Option EC.A)) :
    CRules.derivable1 (mixed_seg EC x lo lo l)
      (CRules.andp (CRules.coq_prop (l = [])) CRules.emp) := by
  simpa [mixed_seg] using
    store_array_rec_nil CRules (Option EC.A) (mixed_at EC x)  lo l

theorem mixed_full_length (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x n : Int) (l : List (Option EC.A)) :
    CRules.derivable1 (mixed_full EC x n l)
      (CRules.coq_prop (Int.ofNat l.length = n)) := by
  simpa [mixed_full] using
    store_array_length CRules (Option EC.A) (mixed_at EC x)  n l

theorem mixed_full_Zlength (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x n : Int) (l : List (Option EC.A)) :
    CRules.derivable1 (mixed_full EC x n l)
      (CRules.coq_prop (Zlength l = n)) := by
  simpa [mixed_full] using
    store_array_Zlength CRules (Option EC.A) (mixed_at EC x)  n l

theorem mixed_missing_i_length (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x i lo hi : Int) (l : List (Option EC.A)) :
    CRules.derivable1 (mixed_missing_i EC x i lo hi l)
      (CRules.coq_prop (Int.ofNat l.length = hi - lo)) := by
  simpa [mixed_missing_i] using
    store_array_missing_i_rec_length CRules (Option EC.A) (mixed_at EC x)
       i lo hi l

theorem mixed_missing_i_Zlength (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x i lo hi : Int) (l : List (Option EC.A)) :
    CRules.derivable1 (mixed_missing_i EC x i lo hi l)
      (CRules.coq_prop (Zlength l = hi - lo)) := by
  simpa [mixed_missing_i] using
    store_array_missing_i_rec_Zlength CRules (Option EC.A) (mixed_at EC x)
       i lo hi l

theorem missing_i_length (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x i lo hi : Int) (l : List EC.A) :
    CRules.derivable1 (missing_i EC x i lo hi l)
      (CRules.coq_prop (Int.ofNat l.length = hi - lo)) := by
  simpa [missing_i] using
    store_array_missing_i_rec_length CRules EC.A (at_ EC x)  i lo hi l

theorem missing_i_Zlength (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x i lo hi : Int) (l : List EC.A) :
    CRules.derivable1 (missing_i EC x i lo hi l)
      (CRules.coq_prop (Zlength l = hi - lo)) := by
  simpa [missing_i] using
    store_array_missing_i_rec_Zlength CRules EC.A (at_ EC x)  i lo hi l

theorem seg_valid (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo hi : Int) (l : List EC.A) :
    CRules.derivable1 (seg EC x lo hi l) (CRules.coq_prop (lo <= hi)) := by
  simpa [seg] using store_array_rec_valid CRules EC.A (at_ EC x)  lo hi l

theorem mixed_seg_valid (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo hi : Int) (l : List (Option EC.A)) :
    CRules.derivable1 (mixed_seg EC x lo hi l)
      (CRules.coq_prop (lo <= hi)) := by
  simpa [mixed_seg] using
    store_array_rec_valid CRules (Option EC.A) (mixed_at EC x)  lo hi l

theorem undef_seg_valid (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo hi : Int) :
    CRules.derivable1 (undef_seg EC x lo hi) (CRules.coq_prop (lo <= hi)) := by
  intro state hs
  change lo <= hi
  by_cases hle : lo <= hi
  · exact hle
  · have hzero : (hi - lo).toNat = 0 := by omega
    simp only [undef_seg, hzero, indexed_undef_seg] at hs
    change lo = hi ∧ _ at hs
    omega

theorem seg_shape_valid (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo hi : Int) :
    CRules.derivable1 (seg_shape EC x lo hi) (CRules.coq_prop (lo <= hi)) := by
  intro state hs
  change lo <= hi
  by_cases hle : lo <= hi
  · exact hle
  · have hzero : (hi - lo).toNat = 0 := by omega
    simp only [seg_shape, hzero, indexed_undef_seg] at hs
    change lo = hi ∧ _ at hs
    omega

@[sac_empty_resource seg emptyList 5]
theorem seg_empty (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo hi : Int) :
    CRules.logic_equiv (seg EC x lo hi [])
      (CRules.andp (CRules.coq_prop (hi = lo)) CRules.emp) := by
  simp only [seg, indexed_seg]
  constructor
  · intro _ hs
    exact ⟨hs.1.symm, hs.2⟩
  · intro _ hs
    exact ⟨hs.1.symm, hs.2⟩

@[sac_empty_resource mixed_seg emptyList 5]
theorem mixed_seg_empty (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo hi : Int) :
    CRules.logic_equiv (mixed_seg EC x lo hi [])
      (CRules.andp (CRules.coq_prop (hi = lo)) CRules.emp) := by
  simp only [mixed_seg, indexed_seg]
  constructor
  · intro _ hs
    exact ⟨hs.1.symm, hs.2⟩
  · intro _ hs
    exact ⟨hs.1.symm, hs.2⟩

@[sac_empty_resource undef_seg sameLastTwo 4]
theorem undef_seg_empty (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo : Int) : CRules.logic_equiv (undef_seg EC x lo lo) CRules.emp := by
  have hzero : (lo - lo).toNat = 0 := by omega
  simp only [undef_seg, hzero, indexed_undef_seg]
  constructor
  · intro _ hs
    exact hs.2
  · intro _ hs
    exact ⟨trivial, hs⟩

@[sac_empty_resource seg_shape sameLastTwo 4]
theorem seg_shape_empty (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo : Int) : CRules.logic_equiv (seg_shape EC x lo lo) CRules.emp := by
  have hzero : (lo - lo).toNat = 0 := by omega
  simp only [seg_shape, hzero, indexed_undef_seg]
  constructor
  · intro _ hs
    exact hs.2
  · intro _ hs
    exact ⟨trivial, hs⟩

theorem seg_unfold (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo hi : Int) (l : List EC.A) (a : EC.A) :
    CRules.logic_equiv (seg EC x lo hi (a :: l))
      (CRules.sepcon (EC.cell (x + lo * EC.sizeA) a) (seg EC x (lo + 1) hi l)) := by
  exact CRules.toContext.logic_equiv_refl _

theorem mixed_seg_unfold (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo hi : Int) (l : List (Option EC.A)) (a : Option EC.A) :
    CRules.logic_equiv (mixed_seg EC x lo hi (a :: l))
      (CRules.sepcon (match a with
        | some v => EC.cell (x + lo * EC.sizeA) v
        | none => EC.undef_cell (x + lo * EC.sizeA))
        (mixed_seg EC x (lo + 1) hi l)) := by
  exact CRules.toContext.logic_equiv_refl _

theorem undef_seg_unfold (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo hi : Int) (h : lo < hi) :
    CRules.logic_equiv (undef_seg EC x lo hi)
      (CRules.sepcon (EC.undef_cell (x + lo * EC.sizeA)) (undef_seg EC x (lo + 1) hi)) := by
  have hcount : (hi - lo).toNat = (hi - (lo + 1)).toNat + 1 := by omega
  unfold undef_seg
  rw [hcount]
  exact CRules.toContext.logic_equiv_refl _

theorem seg_shape_unfold (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo hi : Int) (h : lo < hi) :
    CRules.logic_equiv (seg_shape EC x lo hi)
      (CRules.exp EC.A fun a =>
        CRules.sepcon (EC.cell (x + lo * EC.sizeA) a) (seg_shape EC x (lo + 1) hi)) := by
  have hcount : (hi - lo).toNat = (hi - (lo + 1)).toNat + 1 := by omega
  unfold seg_shape
  rw [hcount]
  exact ex_logic_equiv_sepcon CRules
    (fun a => at_ EC x lo a)
    (indexed_undef_seg CRules
      (fun i => CRules.exp EC.A fun a => at_ EC x i a) (lo + 1) hi (hi - (lo + 1)).toNat)

@[sac_empty_resource missing_i emptyList 6]
theorem missing_i_empty (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x i lo hi : Int) :
    CRules.logic_equiv (missing_i EC x i lo hi []) (CRules.coq_prop False) :=
  CRules.toContext.logic_equiv_refl _

@[sac_empty_resource mixed_missing_i emptyList 6]
theorem mixed_missing_i_empty (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x i lo hi : Int) :
    CRules.logic_equiv (mixed_missing_i EC x i lo hi [])
      (CRules.coq_prop False) :=
  CRules.toContext.logic_equiv_refl _

@[sac_empty_resource undef_missing_i sameLastTwo 5]
theorem undef_missing_i_empty (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x i lo : Int) :
    CRules.derivable1 (undef_missing_i EC x i lo lo) (CRules.coq_prop False) := by
  have hzero : (lo - lo).toNat = 0 := by omega
  simp only [undef_missing_i, hzero, indexed_undef_missing_i]
  exact CRules.toContext.derivable1_refl _

@[sac_empty_resource missing_i_shape sameLastTwo 5]
theorem missing_i_shape_empty (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x i lo : Int) :
    CRules.logic_equiv (missing_i_shape EC x i lo lo)
      (CRules.coq_prop False) := by
  have hzero : (lo - lo).toNat = 0 := by omega
  simp only [missing_i_shape, hzero, indexed_undef_missing_i]
  exact CRules.toContext.logic_equiv_refl _

theorem missing_i_unfold (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x i lo hi : Int) (l : List EC.A) (a : EC.A) :
    CRules.logic_equiv (missing_i EC x i lo hi (a :: l))
      (CRules.orp
        (CRules.andp (CRules.coq_prop (i = lo)) (seg EC x (lo + 1) hi l))
        (CRules.andp (CRules.coq_prop (i > lo))
          (CRules.sepcon (EC.cell (x + lo * EC.sizeA) a)
            (missing_i EC x i (lo + 1) hi l)))) :=
  CRules.toContext.logic_equiv_refl _

theorem mixed_missing_i_unfold (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x i lo hi : Int) (l : List (Option EC.A)) (a : Option EC.A) :
    CRules.logic_equiv (mixed_missing_i EC x i lo hi (a :: l))
      (CRules.orp
        (CRules.andp (CRules.coq_prop (i = lo))
          (mixed_seg EC x (lo + 1) hi l))
        (CRules.andp (CRules.coq_prop (i > lo))
          (CRules.sepcon (mixed_at EC x lo a)
            (mixed_missing_i EC x i (lo + 1) hi l)))) :=
  CRules.toContext.logic_equiv_refl _

theorem undef_missing_i_unfold (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x i lo hi : Int) (h : lo < hi) :
    CRules.logic_equiv (undef_missing_i EC x i lo hi)
      (CRules.orp
        (CRules.andp (CRules.coq_prop (i = lo)) (undef_seg EC x (lo + 1) hi))
        (CRules.andp (CRules.coq_prop (i > lo))
          (CRules.sepcon (EC.undef_cell (x + lo * EC.sizeA))
            (undef_missing_i EC x i (lo + 1) hi)))) := by
  have hcount : (hi - lo).toNat = (hi - (lo + 1)).toNat + 1 := by omega
  unfold undef_missing_i undef_seg
  rw [hcount]
  exact CRules.toContext.logic_equiv_refl _

theorem missing_i_shape_unfold
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x i lo hi : Int) (h : lo < hi) :
    CRules.logic_equiv (missing_i_shape EC x i lo hi)
      (CRules.orp
        (CRules.andp (CRules.coq_prop (i = lo)) (seg_shape EC x (lo + 1) hi))
        (CRules.andp (CRules.coq_prop (i > lo))
          (CRules.sepcon (CRules.exp EC.A fun a => EC.cell (x + lo * EC.sizeA) a)
            (missing_i_shape EC x i (lo + 1) hi)))) := by
  have hcount : (hi - lo).toNat = (hi - (lo + 1)).toNat + 1 := by omega
  unfold missing_i_shape seg_shape
  rw [hcount]
  exact CRules.toContext.logic_equiv_refl _

@[sac_empty_resource full emptyList 4]
theorem full_empty (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x n : Int) :
    CRules.logic_equiv (full EC x n [])
      (CRules.andp (CRules.coq_prop (n = 0)) CRules.emp) := by
  simpa [full, indexed_full] using seg_empty EC x 0 n

@[sac_empty_resource mixed_full emptyList 4]
theorem mixed_full_empty (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x n : Int) :
    CRules.logic_equiv (mixed_full EC x n [])
      (CRules.andp (CRules.coq_prop (n = 0)) CRules.emp) := by
  simpa [mixed_full, indexed_full] using mixed_seg_empty EC x 0 n

@[sac_empty_resource undef_full zeroLast 3]
theorem undef_full_empty (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x : Int) : CRules.logic_equiv (undef_full EC x 0) CRules.emp := by
  simpa [undef_full, indexed_undef_full] using undef_seg_empty EC x 0

@[sac_empty_resource full_shape zeroLast 3]
theorem full_shape_empty (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x : Int) : CRules.logic_equiv (full_shape EC x 0) CRules.emp := by
  simpa [full_shape, indexed_undef_full] using seg_shape_empty EC x 0

theorem full_unfold (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x n : Int) (l : List EC.A) (a : EC.A) :
    CRules.logic_equiv (full EC x n (a :: l))
      (CRules.sepcon (EC.cell x a) (seg EC x 1 n l)) := by
  change CRules.logic_equiv (CRules.sepcon (at_ EC x 0 a) (seg EC x 1 n l)) _
  simp only [at_, index_addr, Int.zero_mul, Int.add_zero]
  exact CRules.toContext.logic_equiv_refl _

theorem mixed_full_unfold (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x n : Int) (l : List (Option EC.A)) (a : Option EC.A) :
    CRules.logic_equiv (mixed_full EC x n (a :: l))
      (CRules.sepcon (mixed_at EC x 0 a) (mixed_seg EC x 1 n l)) :=
  CRules.toContext.logic_equiv_refl _

theorem undef_full_unfold (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x n : Int) (_l : List EC.A) (h : n >= 0) :
    CRules.logic_equiv (undef_full EC x (n + 1))
      (CRules.sepcon (EC.undef_cell x) (undef_seg EC x 1 (n + 1))) := by
  have hcount : (n + 1).toNat = n.toNat + 1 := by omega
  have htail : (n + 1 - 1).toNat = n.toNat := by omega
  unfold undef_full indexed_undef_full undef_seg
  rw [hcount, htail]
  simp only [indexed_undef_seg, undef_at, index_addr, Int.zero_mul, Int.add_zero]
  exact CRules.toContext.logic_equiv_refl _

theorem full_shape_unfold (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x n : Int) (_l : List EC.A) (h : n >= 0) :
    CRules.logic_equiv (full_shape EC x (n + 1))
      (CRules.exp EC.A fun a =>
        CRules.sepcon (EC.cell x a) (seg_shape EC x 1 (n + 1))) := by
  have hcount : (n + 1).toNat = n.toNat + 1 := by omega
  have htail : (n + 1 - 1).toNat = n.toNat := by omega
  unfold full_shape indexed_undef_full seg_shape
  rw [hcount, htail]
  simpa only [indexed_undef_seg, at_, index_addr, Int.zero_mul, Int.add_zero] using
    (ex_logic_equiv_sepcon CRules
      (fun a => at_ EC x 0 a)
      (indexed_undef_seg CRules
        (fun i => CRules.exp EC.A fun a => at_ EC x i a) 1 (n + 1) n.toNat))

end SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib
