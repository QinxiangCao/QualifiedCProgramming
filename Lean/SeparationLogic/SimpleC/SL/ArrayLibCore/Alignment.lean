import SimpleC.SL.ArrayLibCore.SplitMerge

namespace SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib

open AUXLib
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.Mem
open SimpleC.SL.StoreAux.StoreLibSig
open Unifysl.LogicGenerator.demo932

variable {Arch : SimpleC.SL.CArch.CArchSig}
variable {Endian : SimpleC.SL.CArch.CEndianSig}
variable {CRules : SeparationLogicSig}
variable {DePredSig : DerivedPredSig Arch Endian CRules}
variable {SLibSig : SimpleC.SL.StoreAux.StoreLibSig Arch Endian CRules DePredSig}

private theorem indexed_undef_seg_mono
    (source target : Int -> CRules.expr)
    (hstore : forall i, CRules.derivable1 (source i) (target i))
    (lo hi : Int) (n : Nat) :
    CRules.derivable1
      (indexed_undef_seg CRules source lo hi n)
      (indexed_undef_seg CRules target lo hi n) := by
  induction n generalizing lo with
  | zero => exact CRules.toContext.derivable1_refl _
  | succ n ih =>
      simp only [indexed_undef_seg]
      exact CRules.toContext.derivable1_sepcon_mono _ _ _ _
        (hstore lo) (ih (lo := lo + 1))

theorem seg_shape_to_undef_seg
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) (x lo hi : Int) :
    CRules.derivable1 (seg_shape EC x lo hi) (undef_seg EC x lo hi) := by
  apply indexed_undef_seg_mono
  intro i
  apply Automation.exp_left_rule
  intro a
  exact EC.cell_to_undef (index_addr EC x i) a

theorem full_shape_to_undef_full
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) (x n : Int) :
    CRules.derivable1 (full_shape EC x n) (undef_full EC x n) := by
  have hResult := CRules.toContext.derivable1_trans _ _ _
    (full_shape_to_seg_shape EC x n)
    (CRules.toContext.derivable1_trans _ _ _
      (seg_shape_to_undef_seg EC x 0 n)
      (undef_seg_to_undef_full EC x 0 n))
  simpa only [Int.zero_mul, Int.add_zero, Int.sub_zero] using hResult

private theorem indexed_undef_seg_to_align
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo hi : Int) (n : Nat) (hn : n = (hi - lo).toNat) :
    CRules.derivable1
      (indexed_undef_seg CRules (undef_at EC x) lo hi n)
      (store_align_n Arch CRules ((hi - lo) * EC.sizeA)) := by
  induction n generalizing lo hi with
  | zero =>
      simp only [indexed_undef_seg]
      apply coq_prop_andp_left
      intro hEq
      have hBytes : (hi - lo) * EC.sizeA = 0 := by rw [hEq]; simp
      rw [hBytes]
      exact emp_to_store_align_zero CRules
  | succ n ih =>
      have hnTail : n = (hi - (lo + 1)).toNat := by omega
      simp only [indexed_undef_seg]
      have hTail := ih (lo := lo + 1) (hi := hi) hnTail
      have hCombined := CRules.toContext.derivable1_trans _ _ _
        (CRules.toContext.derivable1_sepcon_mono _ _ _ _
          (EC.undef_cell_to_align (index_addr EC x lo)) hTail)
        (store_align_merge CRules EC.sizeA ((hi - (lo + 1)) * EC.sizeA))
      have hBytes :
          EC.sizeA + (hi - (lo + 1)) * EC.sizeA =
            (hi - lo) * EC.sizeA := by
        calc
          EC.sizeA + (hi - (lo + 1)) * EC.sizeA =
              1 * EC.sizeA + (hi - (lo + 1)) * EC.sizeA := by simp
          _ = (1 + (hi - (lo + 1))) * EC.sizeA := by
            rw [Int.add_mul]
          _ = (hi - lo) * EC.sizeA := by
            congr 1
            omega
      rw [hBytes] at hCombined
      exact hCombined

theorem undef_seg_to_align
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) (x lo hi : Int) :
    CRules.derivable1 (undef_seg EC x lo hi)
      (store_align_n Arch CRules ((hi - lo) * EC.sizeA)) := by
  exact indexed_undef_seg_to_align EC x lo hi (hi - lo).toNat rfl

theorem seg_to_align
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo hi : Int) (l : List EC.A) :
    CRules.derivable1 (seg EC x lo hi l)
      (store_align_n Arch CRules ((hi - lo) * EC.sizeA)) :=
  CRules.toContext.derivable1_trans _ _ _
    (seg_to_undef_seg EC x lo hi l) (undef_seg_to_align EC x lo hi)

theorem mixed_seg_to_align
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo hi : Int) (l : List (Option EC.A)) :
    CRules.derivable1 (mixed_seg EC x lo hi l)
      (store_align_n Arch CRules ((hi - lo) * EC.sizeA)) :=
  CRules.toContext.derivable1_trans _ _ _
    (mixed_seg_to_undef_seg EC x lo hi l) (undef_seg_to_align EC x lo hi)

theorem seg_shape_to_align
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) (x lo hi : Int) :
    CRules.derivable1 (seg_shape EC x lo hi)
      (store_align_n Arch CRules ((hi - lo) * EC.sizeA)) :=
  CRules.toContext.derivable1_trans _ _ _
    (seg_shape_to_undef_seg EC x lo hi) (undef_seg_to_align EC x lo hi)

theorem full_to_align
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x n : Int) (l : List EC.A) :
    CRules.derivable1 (full EC x n l)
      (store_align_n Arch CRules (n * EC.sizeA)) := by
  have hResult := CRules.toContext.derivable1_trans _ _ _
    (full_to_seg EC x n l) (seg_to_align EC x 0 n l)
  simpa only [Int.sub_zero] using hResult

theorem mixed_full_to_align
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x n : Int) (l : List (Option EC.A)) :
    CRules.derivable1 (mixed_full EC x n l)
      (store_align_n Arch CRules (n * EC.sizeA)) := by
  have hResult := CRules.toContext.derivable1_trans _ _ _
    (mixed_full_to_mixed_seg EC x n l) (mixed_seg_to_align EC x 0 n l)
  simpa only [Int.sub_zero] using hResult

theorem undef_full_to_align
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) (x n : Int) :
    CRules.derivable1 (undef_full EC x n)
      (store_align_n Arch CRules (n * EC.sizeA)) := by
  have hResult := CRules.toContext.derivable1_trans _ _ _
    (undef_full_to_undef_seg EC x n) (undef_seg_to_align EC x 0 n)
  simpa only [Int.sub_zero] using hResult

theorem full_shape_to_align
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) (x n : Int) :
    CRules.derivable1 (full_shape EC x n)
      (store_align_n Arch CRules (n * EC.sizeA)) := by
  have hResult := CRules.toContext.derivable1_trans _ _ _
    (full_shape_to_seg_shape EC x n) (seg_shape_to_align EC x 0 n)
  simpa only [Int.sub_zero] using hResult

theorem undef_full_valid
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) (x n : Int) :
    CRules.derivable1 (undef_full EC x n) (CRules.coq_prop (0 <= n)) := by
  intro _ hs
  change 0 <= n
  by_cases hn : 0 <= n
  · exact hn
  · have hzero : n.toNat = 0 := by omega
    simp only [undef_full, indexed_undef_full, hzero, indexed_undef_seg] at hs
    change 0 = n ∧ _ at hs
    omega

theorem full_shape_valid
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) (x n : Int) :
    CRules.derivable1 (full_shape EC x n) (CRules.coq_prop (0 <= n)) := by
  intro _ hs
  change 0 <= n
  by_cases hn : 0 <= n
  · exact hn
  · have hzero : n.toNat = 0 := by omega
    simp only [full_shape, indexed_undef_full, hzero, indexed_undef_seg] at hs
    change 0 = n ∧ _ at hs
    omega

private theorem length_range_of_valid_align
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (P : CRules.expr) (count : Int)
    (hvalid : CRules.derivable1 P (CRules.coq_prop (0 <= count)))
    (halign : CRules.derivable1 P
      (store_align_n Arch CRules (count * EC.sizeA))) :
    CRules.derivable1 P
      (CRules.coq_prop
        (0 <= count * EC.sizeA ∧
          count * EC.sizeA <= Arch.addr_max_unsigned + 1)) := by
  intro state hs
  exact store_align_n_range (Arch := Arch) CRules (count * EC.sizeA)
    state (halign state hs)

theorem seg_length_range
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo hi : Int) (l : List EC.A) :
    CRules.derivable1 (seg EC x lo hi l)
      (CRules.coq_prop
        (0 <= (hi - lo) * EC.sizeA ∧
          (hi - lo) * EC.sizeA <= Arch.addr_max_unsigned + 1)) :=
  length_range_of_valid_align EC (seg EC x lo hi l) (hi - lo)
    (by
      intro state hs
      have hv := seg_valid EC x lo hi l state hs
      change 0 <= hi - lo
      exact Int.sub_nonneg.mpr hv)
    (seg_to_align EC x lo hi l)

theorem mixed_seg_length_range
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo hi : Int) (l : List (Option EC.A)) :
    CRules.derivable1 (mixed_seg EC x lo hi l)
      (CRules.coq_prop
        (0 <= (hi - lo) * EC.sizeA ∧
          (hi - lo) * EC.sizeA <= Arch.addr_max_unsigned + 1)) :=
  length_range_of_valid_align EC (mixed_seg EC x lo hi l) (hi - lo)
    (by
      intro state hs
      have hv := mixed_seg_valid EC x lo hi l state hs
      change 0 <= hi - lo
      exact Int.sub_nonneg.mpr hv)
    (mixed_seg_to_align EC x lo hi l)

theorem undef_seg_length_range
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) (x lo hi : Int) :
    CRules.derivable1 (undef_seg EC x lo hi)
      (CRules.coq_prop
        (0 <= (hi - lo) * EC.sizeA ∧
          (hi - lo) * EC.sizeA <= Arch.addr_max_unsigned + 1)) :=
  length_range_of_valid_align EC (undef_seg EC x lo hi) (hi - lo)
    (by
      intro state hs
      have hv := undef_seg_valid EC x lo hi state hs
      change 0 <= hi - lo
      exact Int.sub_nonneg.mpr hv)
    (undef_seg_to_align EC x lo hi)

theorem seg_shape_length_range
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) (x lo hi : Int) :
    CRules.derivable1 (seg_shape EC x lo hi)
      (CRules.coq_prop
        (0 <= (hi - lo) * EC.sizeA ∧
          (hi - lo) * EC.sizeA <= Arch.addr_max_unsigned + 1)) :=
  length_range_of_valid_align EC (seg_shape EC x lo hi) (hi - lo)
    (by
      intro state hs
      have hv := seg_shape_valid EC x lo hi state hs
      change 0 <= hi - lo
      exact Int.sub_nonneg.mpr hv)
    (seg_shape_to_align EC x lo hi)

theorem full_length_range
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x n : Int) (l : List EC.A) :
    CRules.derivable1 (full EC x n l)
      (CRules.coq_prop
        (0 <= n * EC.sizeA ∧ n * EC.sizeA <= Arch.addr_max_unsigned + 1)) :=
  length_range_of_valid_align EC (full EC x n l) n
    (by
      intro state hs
      have hlen := full_length EC x n l state hs
      rw [← hlen]
      exact Int.natCast_nonneg _)
    (full_to_align EC x n l)

theorem mixed_full_length_range
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x n : Int) (l : List (Option EC.A)) :
    CRules.derivable1 (mixed_full EC x n l)
      (CRules.coq_prop
        (0 <= n * EC.sizeA ∧ n * EC.sizeA <= Arch.addr_max_unsigned + 1)) :=
  length_range_of_valid_align EC (mixed_full EC x n l) n
    (by
      intro state hs
      have hlen := mixed_full_length EC x n l state hs
      rw [← hlen]
      exact Int.natCast_nonneg _)
    (mixed_full_to_align EC x n l)

theorem undef_full_length_range
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) (x n : Int) :
    CRules.derivable1 (undef_full EC x n)
      (CRules.coq_prop
        (0 <= n * EC.sizeA ∧ n * EC.sizeA <= Arch.addr_max_unsigned + 1)) :=
  length_range_of_valid_align EC (undef_full EC x n) n
    (undef_full_valid EC x n) (undef_full_to_align EC x n)

theorem full_shape_length_range
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) (x n : Int) :
    CRules.derivable1 (full_shape EC x n)
      (CRules.coq_prop
        (0 <= n * EC.sizeA ∧ n * EC.sizeA <= Arch.addr_max_unsigned + 1)) :=
  length_range_of_valid_align EC (full_shape EC x n) n
    (full_shape_valid EC x n) (full_shape_to_align EC x n)

end SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib
