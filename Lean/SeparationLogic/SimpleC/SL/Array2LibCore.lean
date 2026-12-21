import SimpleC.SL.ArrayLib

namespace SimpleC.SL.Array2LibCore

open AUXLib
open SimpleC.SL.CArch
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.Mem
open SimpleC.SL.StoreAux
open SimpleC.SL.ArrayLibCore
open SimpleC.SL.ArrayLibCore.ArrayLibCoreSig
open Unifysl.LogicGenerator.demo932
open scoped SimpleC.SL.SAC

structure Array2LibCoreSig
    (_Arch : CArchSig) (_Endian : CEndianSig)
    (_CRules : SeparationLogicSig)
    (_DePredSig : DerivedPredSig _Arch _Endian _CRules)
    (_SLibSig : StoreLibSig _Arch _Endian _CRules _DePredSig)
    (_ALibSig : SimpleC.SL.ArrayLib.ArrayLibSig
      _Arch _Endian _CRules _DePredSig _SLibSig) :
    Type where

namespace Array2LibCoreSig

def canonical (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig)
    (ALibSig : SimpleC.SL.ArrayLib.ArrayLibSig
      Arch Endian CRules DePredSig SLibSig) :
    Array2LibCoreSig Arch Endian CRules DePredSig SLibSig ALibSig := {}

private theorem store_array_rec_to_undef_array_rec_with_length
    (CRules : SeparationLogicSig) (B : Type)
    (P : Int -> B -> CRules.expr)
    (U : Int -> CRules.expr)
    (P_to_U : forall lo b,
      CRules.derivable1 (P lo b) (U lo))
    (lo hi : Int) (l : List B) (hlen : Zlength l = hi - lo) :
    CRules.derivable1 (indexed_seg CRules P lo hi l)
      (indexed_undef_seg CRules U lo hi (hi - lo).toNat) := by
  induction l generalizing lo with
  | nil =>
      have hzero : (hi - lo).toNat = 0 := by
        rw [← hlen]
        simp
      simp only [indexed_seg, hzero, indexed_undef_seg]
      intro _ hs
      exact ⟨hs.1, hs.2⟩
  | cons b l ih =>
      have hcount : (hi - lo).toNat = Nat.succ l.length := by
        rw [← hlen]
        simp [Zlength]
      have htail : Zlength l = hi - (lo + 1) := by
        simp only [Zlength_cons] at hlen
        omega
      have htailCount : (hi - (lo + 1)).toNat = l.length := by
        rw [← htail]
        simp [Zlength]
      have ihTail : CRules.derivable1
          (indexed_seg CRules P (lo + 1) hi l)
          (indexed_undef_seg CRules U (lo + 1) hi l.length) := by
        simpa only [htailCount] using ih (lo := lo + 1) htail
      simp only [indexed_seg, hcount, indexed_undef_seg]
      exact CRules.toContext.derivable1_sepcon_mono _ _ _ _
        (P_to_U lo b) ihTail

theorem store_array_rec_to_undef_array_rec
    (CRules : SeparationLogicSig) (B : Type)
    (P : Int -> B -> CRules.expr)
    (U : Int -> CRules.expr)
    (P_to_U : forall lo b,
      CRules.derivable1 (P lo b) (U lo))
    (lo hi : Int) (l : List B) :
    CRules.derivable1 (indexed_seg CRules P lo hi l)
      (indexed_undef_seg CRules U lo hi (hi - lo).toNat) := by
  intro state hs
  have hlen := store_array_rec_Zlength CRules B P lo hi l state hs
  change Zlength l = hi - lo at hlen
  exact store_array_rec_to_undef_array_rec_with_length
    CRules B P U P_to_U lo hi l hlen state hs

theorem store_array_to_undef_array
    (CRules : SeparationLogicSig) (B : Type)
    (P : Int -> B -> CRules.expr)
    (U : Int -> CRules.expr)
    (P_to_U : forall lo b,
      CRules.derivable1 (P lo b) (U lo))
    (n : Int) (l : List B) :
    CRules.derivable1 (indexed_full CRules P n l)
      (indexed_undef_full CRules U n) := by
  simpa only [indexed_full, indexed_undef_full, Int.sub_zero] using
    store_array_rec_to_undef_array_rec CRules B P U
      P_to_U 0 n l

private theorem store_undef_array_rec_split_to_missing_i_aux
    (CRules : SeparationLogicSig)
    (U : Int -> CRules.expr)
    (lo i hi : Int) (len : Nat)
    (hlen : len = (hi - lo).toNat) (hiRange : lo <= i ∧ i < hi) :
    CRules.derivable1 (indexed_undef_seg CRules U lo hi len)
      (CRules.sepcon (U i)
        (indexed_undef_missing_i CRules U i lo hi len)) := by
  induction len generalizing lo with
  | zero =>
      omega
  | succ len ih =>
      have htailLen : len = (hi - (lo + 1)).toNat := by omega
      simp only [indexed_undef_seg, indexed_undef_missing_i]
      by_cases heq : i = lo
      · subst i
        exact CRules.toContext.derivable1_sepcon_mono _ _ _ _
          (CRules.toContext.derivable1_refl _)
          (Automation.orp_intros_left
            (coq_prop_andp_right CRules (lo = lo) _ _
              (CRules.toContext.derivable1_refl _) rfl))
      · have hgt : i > lo := by omega
        have hTail := ih (lo := lo + 1) htailLen (by omega)
        refine CRules.toContext.derivable1_trans _ _ _
          (CRules.toContext.derivable1_sepcon_mono _ _ _ _
            (CRules.toContext.derivable1_refl _) hTail) ?_
        refine CRules.toContext.derivable1_trans _ _ _
          (Automation.logic_equiv_sepcon_swap_rule CRules
            (U lo) (U i)
            (indexed_undef_missing_i CRules U
              i (lo + 1) hi len)).left ?_
        exact CRules.toContext.derivable1_sepcon_mono _ _ _ _
          (CRules.toContext.derivable1_refl _)
          (Automation.orp_intros_right
            (coq_prop_andp_right CRules (i > lo) _ _
              (CRules.toContext.derivable1_refl _) hgt))

theorem store_undef_array_rec_split_to_missing_i
    (CRules : SeparationLogicSig)
    (U : Int -> CRules.expr)
    (lo i hi : Int) (h : lo <= i ∧ i < hi) :
    CRules.derivable1
      (indexed_undef_seg CRules U lo hi (hi - lo).toNat)
      (CRules.sepcon (U i)
        (indexed_undef_missing_i CRules U
          i lo hi (hi - lo).toNat)) :=
  store_undef_array_rec_split_to_missing_i_aux CRules U
    lo i hi (hi - lo).toNat rfl h

theorem store_undef_array_split_to_missing_i
    (CRules : SeparationLogicSig)
    (U : Int -> CRules.expr)
    (i n : Int) (h : 0 <= i ∧ i < n) :
    CRules.derivable1 (indexed_undef_full CRules U n)
      (CRules.sepcon (U i)
        (indexed_undef_missing_i CRules U i 0 n n.toNat)) := by
  simpa only [indexed_undef_full, Int.sub_zero] using
    store_undef_array_rec_split_to_missing_i CRules U 0 i n h

namespace Array2Lib

variable {Arch : CArchSig} {Endian : CEndianSig}
variable {CRules : SeparationLogicSig}
variable {DePredSig : DerivedPredSig Arch Endian CRules}
variable {SLibSig : StoreLibSig Arch Endian CRules DePredSig}

/-- Coq `Module ElemArray := ArrayLib EC`, represented as a transparent
first-class view so the complete migrated `ArrayFacade` API remains available. -/
abbrev ElemArray (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) :
    SimpleC.SL.ArrayLib.ArrayLibSig.ArrayFacade
      Arch Endian CRules DePredSig SLibSig :=
  ⟨EC⟩

def row_addr (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x : addr) (m i : Int) : addr :=
  x + i * m * EC.sizeA

def row_at (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x : addr) (m i : Int) (row : List EC.A) : CRules.expr :=
  (ElemArray EC).full (row_addr EC x m i) m row

def mixed_row_at (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x : addr) (m i : Int) (row : List (Option EC.A)) : CRules.expr :=
  (ElemArray EC).mixed_full (row_addr EC x m i) m row

def undef_row_at (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x : addr) (m i : Int) : CRules.expr :=
  (ElemArray EC).undef_full (row_addr EC x m i) m

theorem row_at_shift (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x m shift i : Int) (row : List EC.A) :
    row_at EC (x + shift * (m * EC.sizeA)) m (i - shift) row =
      row_at EC x m i row := by
  unfold row_at row_addr
  have h : x + shift * (m * EC.sizeA) + (i - shift) * m * EC.sizeA =
      x + i * m * EC.sizeA := by ring
  rw [h]

theorem undef_row_at_shift (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x m shift i : Int) :
    undef_row_at EC (x + shift * (m * EC.sizeA)) m (i - shift) =
      undef_row_at EC x m i := by
  unfold undef_row_at row_addr
  have h : x + shift * (m * EC.sizeA) + (i - shift) * m * EC.sizeA =
      x + i * m * EC.sizeA := by ring
  rw [h]

def full (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x : addr) (n m : Int) (rows : List (List EC.A)) : CRules.expr :=
  indexed_full CRules (row_at EC x m) n rows

def missing_i (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x : addr) (i lo hi m : Int) (rows : List (List EC.A)) : CRules.expr :=
  indexed_missing_i CRules (row_at EC x m) i lo hi rows

def mixed_full (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x : addr) (n m : Int) (rows : List (List (Option EC.A))) : CRules.expr :=
  indexed_full CRules (mixed_row_at EC x m) n rows

def mixed_missing_i (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x : addr) (i lo hi m : Int)
    (rows : List (List (Option EC.A))) : CRules.expr :=
  indexed_missing_i CRules (mixed_row_at EC x m) i lo hi rows

def undef_full (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x : addr) (n m : Int) : CRules.expr :=
  indexed_undef_full CRules (undef_row_at EC x m) n

def undef_missing_i (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x : addr) (i lo hi m : Int) : CRules.expr :=
  indexed_undef_missing_i CRules (undef_row_at EC x m)
    i lo hi (hi - lo).toNat

theorem full_Zlength (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x n m : Int) (rows : List (List EC.A)) :
    CRules.derivable1 (full EC x n m rows)
      (CRules.coq_prop (Zlength rows = n)) := by
  exact store_array_Zlength CRules (List EC.A) (row_at EC x m) n rows

theorem mixed_full_Zlength (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x n m : Int) (rows : List (List (Option EC.A))) :
    CRules.derivable1 (mixed_full EC x n m rows)
      (CRules.coq_prop (Zlength rows = n)) := by
  exact store_array_Zlength CRules (List (Option EC.A))
    (mixed_row_at EC x m) n rows

theorem missing_i_Zlength (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x i lo hi m : Int) (rows : List (List EC.A)) :
    CRules.derivable1 (missing_i EC x i lo hi m rows)
      (CRules.coq_prop (Zlength rows = hi - lo)) := by
  exact store_array_missing_i_rec_Zlength CRules (List EC.A)
    (row_at EC x m) i lo hi rows

theorem mixed_missing_i_Zlength
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x i lo hi m : Int) (rows : List (List (Option EC.A))) :
    CRules.derivable1 (mixed_missing_i EC x i lo hi m rows)
      (CRules.coq_prop (Zlength rows = hi - lo)) := by
  exact store_array_missing_i_rec_Zlength CRules (List (Option EC.A))
    (mixed_row_at EC x m) i lo hi rows

theorem full_valid (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x n m : Int) (rows : List (List EC.A)) :
    CRules.derivable1 (full EC x n m rows) (CRules.coq_prop (0 <= n)) := by
  exact store_array_valid CRules (List EC.A) (row_at EC x m) n rows

theorem mixed_full_valid (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x n m : Int) (rows : List (List (Option EC.A))) :
    CRules.derivable1 (mixed_full EC x n m rows)
      (CRules.coq_prop (0 <= n)) := by
  exact store_array_valid CRules (List (Option EC.A))
    (mixed_row_at EC x m) n rows

theorem row_at_to_undef_row_at
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x m i : Int) (row : List EC.A) :
    CRules.derivable1 (row_at EC x m i row) (undef_row_at EC x m i) := by
  exact ArrayLib.full_to_undef_full EC (row_addr EC x m i) m row

theorem mixed_row_at_to_undef_row_at
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x m i : Int) (row : List (Option EC.A)) :
    CRules.derivable1 (mixed_row_at EC x m i row)
      (undef_row_at EC x m i) := by
  exact ArrayLib.mixed_full_to_undef_full EC (row_addr EC x m i) m row

theorem full_split_to_missing_i
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x i n m : Int) (rows : List (List EC.A)) (h : 0 <= i ∧ i < n) :
    CRules.derivable1 (full EC x n m rows)
      (CRules.sepcon
        (ArrayLib.full EC (row_addr EC x m i) m (Znth i rows []))
        (missing_i EC x i 0 n m rows)) := by
  exact store_array_split_to_missing_i CRules (List EC.A)
    (row_at EC x m) i n rows [] h

theorem missing_i_merge_to_full
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x i n m : Int) (rows : List (List EC.A)) (row : List EC.A)
    (h : 0 <= i ∧ i < n) :
    CRules.derivable1
      (CRules.sepcon (ArrayLib.full EC (row_addr EC x m i) m row)
        (missing_i EC x i 0 n m rows))
      (full EC x n m (replace_Znth i row rows)) := by
  exact store_array_missing_i_merge_to_array CRules (List EC.A)
    (row_at EC x m) i n row rows h

theorem mixed_full_split_to_mixed_missing_i
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x i n m : Int) (rows : List (List (Option EC.A)))
    (h : 0 <= i ∧ i < n) :
    CRules.derivable1 (mixed_full EC x n m rows)
      (CRules.sepcon
        (ArrayLib.mixed_full EC (row_addr EC x m i) m (Znth i rows []))
        (mixed_missing_i EC x i 0 n m rows)) := by
  exact store_array_split_to_missing_i CRules (List (Option EC.A))
    (mixed_row_at EC x m) i n rows [] h

theorem mixed_missing_i_merge_to_mixed_full
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x i n m : Int) (rows : List (List (Option EC.A)))
    (row : List (Option EC.A)) (h : 0 <= i ∧ i < n) :
    CRules.derivable1
      (CRules.sepcon
        (ArrayLib.mixed_full EC (row_addr EC x m i) m row)
        (mixed_missing_i EC x i 0 n m rows))
      (mixed_full EC x n m (replace_Znth i row rows)) := by
  exact store_array_missing_i_merge_to_array CRules (List (Option EC.A))
    (mixed_row_at EC x m) i n row rows h

theorem undef_full_split_to_undef_missing_i
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x i n m : Int) (h : 0 <= i ∧ i < n) :
    CRules.derivable1 (undef_full EC x n m)
      (CRules.sepcon (ArrayLib.undef_full EC (row_addr EC x m i) m)
        (undef_missing_i EC x i 0 n m)) := by
  simpa only [undef_full, undef_row_at, undef_missing_i, Int.sub_zero] using
    store_undef_array_split_to_missing_i CRules
      (undef_row_at EC x m) i n h

theorem full_to_undef_full
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x n m : Int) (rows : List (List EC.A)) :
    CRules.derivable1 (full EC x n m rows) (undef_full EC x n m) := by
  exact store_array_to_undef_array CRules (List EC.A)
    (row_at EC x m) (undef_row_at EC x m)
    (fun i row => row_at_to_undef_row_at EC x m i row) n rows

theorem mixed_full_to_undef_full
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x n m : Int) (rows : List (List (Option EC.A))) :
    CRules.derivable1 (mixed_full EC x n m rows) (undef_full EC x n m) := by
  exact store_array_to_undef_array CRules (List (Option EC.A))
    (mixed_row_at EC x m) (undef_row_at EC x m)
    (fun i row => mixed_row_at_to_undef_row_at EC x m i row) n rows

theorem undef_full_valid (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x n m : Int) :
    CRules.derivable1 (undef_full EC x n m) (CRules.coq_prop (0 <= n)) := by
  intro _ hs
  change 0 <= n
  by_cases hn : 0 <= n
  · exact hn
  · have hzero : n.toNat = 0 := by omega
    simp only [undef_full, indexed_undef_full, hzero,
      indexed_undef_seg] at hs
    change 0 = n ∧ _ at hs
    omega

private theorem undef_rows_to_mixed
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (k : Nat) (x lo hi m : Int) :
    CRules.derivable1 (indexed_undef_seg CRules (undef_row_at EC x m) lo hi k)
      (indexed_seg CRules (mixed_row_at EC x m) lo hi
        (List.replicate k (List.replicate m.toNat none))) := by
  induction k generalizing lo with
  | zero => exact CRules.toContext.derivable1_refl _
  | succ k ih =>
      simp only [indexed_undef_seg, List.replicate_succ, indexed_seg]
      exact CRules.toContext.derivable1_sepcon_mono _ _ _ _
        (ArrayLib.undef_full_to_mixed_full EC (row_addr EC x m lo) m)
        (ih (lo + 1))

theorem undef_full_to_mixed_full
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) (x n m : Int) :
    CRules.derivable1 (undef_full EC x n m)
      (mixed_full EC x n m (List.replicate n.toNat (List.replicate m.toNat none))) :=
  undef_rows_to_mixed EC n.toNat x 0 n m

private theorem mixed_rows_to_rows
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (rows : List (List EC.A)) (x lo hi m : Int) :
    CRules.derivable1
      (indexed_seg CRules (mixed_row_at EC x m) lo hi
        (rows.map (List.map Option.some)))
      (indexed_seg CRules (row_at EC x m) lo hi rows) := by
  induction rows generalizing lo with
  | nil => exact CRules.toContext.derivable1_refl _
  | cons row rows ih =>
      simp only [List.map_cons, indexed_seg]
      exact CRules.toContext.derivable1_sepcon_mono _ _ _ _
        (ArrayLib.mixed_full_to_full EC (row_addr EC x m lo) m row)
        (ih (lo + 1))

theorem mixed_full_to_full
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x n m : Int) (rows : List (List EC.A)) :
    CRules.derivable1 (mixed_full EC x n m (rows.map (List.map Option.some)))
      (full EC x n m rows) :=
  mixed_rows_to_rows EC rows x 0 n m

private theorem rows_flatten
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (rows : List (List EC.A)) (x lo hi m : Int)
    (hlen : Zlength rows = hi - lo) (hm : 0 ≤ m) :
    CRules.derivable1 (indexed_seg CRules (row_at EC x m) lo hi rows)
      (ArrayLib.full EC (row_addr EC x m lo) ((hi - lo) * m) rows.flatten) := by
  induction rows generalizing lo with
  | nil =>
      intro st hs
      apply (ArrayLib.full_empty EC (row_addr EC x m lo) ((hi - lo) * m)).right st
      have heq : lo = hi := hs.1
      exact ⟨by change (hi - lo) * m = 0; rw [heq]; ring, hs.2⟩
  | cons row rows ih =>
      have htlen : Zlength rows = hi - (lo + 1) := by
        rw [Zlength_cons] at hlen
        omega
      have hnonneg := Zlength_nonneg rows
      have hbounds : 0 ≤ m ∧ m ≤ (hi - lo) * m := by
        constructor
        · exact hm
        · nlinarith
      have haddr : row_addr EC x m (lo + 1) = row_addr EC x m lo + m * EC.sizeA := by
        unfold row_addr
        ring
      have hsize : (hi - (lo + 1)) * m = (hi - lo) * m - m := by ring
      have htail := ih (lo + 1) htlen
      rw [haddr, hsize] at htail
      exact CRules.toContext.derivable1_trans _ _ _
        (CRules.toContext.derivable1_sepcon_mono _ _ _ _
          (CRules.toContext.derivable1_refl _) htail)
        (ArrayLib.full_merge_to_full EC (row_addr EC x m lo) m ((hi - lo) * m)
          row rows.flatten hbounds)

theorem full_flatten
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x n m : Int) (rows : List (List EC.A)) (hm : 0 ≤ m) :
    CRules.derivable1 (full EC x n m rows)
      (ArrayLib.full EC x (n * m) rows.flatten) := by
  intro st hs
  have hlen : Zlength rows = n := full_Zlength EC x n m rows st hs
  have h := rows_flatten EC rows x 0 n m (by omega) hm st hs
  simpa only [row_addr, Int.zero_mul, Int.add_zero, Int.sub_zero] using h

private theorem rows_concat_length
    (rows : List (List A)) (m : Int) (hrows : Forall (fun row => Zlength row = m) rows) :
    Zlength rows.flatten = Zlength rows * m := by
  induction hrows with
  | nil => simp only [List.flatten_nil, Zlength_nil, Int.zero_mul]
  | @cons row rows hr _ ih =>
      simp only [List.flatten_cons, Zlength_app, Zlength_cons, hr, ih]
      ring

private theorem rows_unflatten
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (rows : List (List EC.A)) (x lo m : Int)
    (hrows : Forall (fun row => Zlength row = m) rows) (hm : 0 ≤ m) :
    CRules.derivable1
      (ArrayLib.full EC (row_addr EC x m lo) (Zlength rows * m) rows.flatten)
      (indexed_seg CRules (row_at EC x m) lo (lo + Zlength rows) rows) := by
  induction hrows generalizing lo with
  | nil =>
      intro st hs
      have he := (ArrayLib.full_empty EC (row_addr EC x m lo) (Zlength ([] : List (List EC.A)) * m)).left st hs
      exact ⟨by change lo = lo + Zlength ([] : List (List EC.A)); simp, he.2⟩
  | @cons row rows hr hrows ih =>
      have htlen := rows_concat_length rows m hrows
      have hnonneg := Zlength_nonneg rows
      have hsplit := ArrayLib.full_split_to_full EC (row_addr EC x m lo) m
        ((Zlength rows + 1) * m) (row ++ rows.flatten) (by constructor; exact hm; nlinarith)
      have hfirst : sublist 0 m (row ++ rows.flatten) = row := by
        rw [← hr]
        exact sublist_app_exact1 row rows.flatten
      have hsecond : sublist m ((Zlength rows + 1) * m) (row ++ rows.flatten) = rows.flatten := by
        rw [sublist_split_app_r m ((Zlength rows + 1) * m) m row rows.flatten hr
          (by constructor; rfl; nlinarith)]
        rw [Int.sub_self]
        apply sublist_self
        nlinarith
      have haddr : row_addr EC x m lo + m * EC.sizeA = row_addr EC x m (lo + 1) := by
        unfold row_addr
        ring
      have hsize : (Zlength rows + 1) * m - m = Zlength rows * m := by ring
      rw [hfirst, hsecond, haddr, hsize] at hsplit
      have h := CRules.toContext.derivable1_trans _ _ _ hsplit
        (CRules.toContext.derivable1_sepcon_mono _ _ _ _
          (CRules.toContext.derivable1_refl _) (ih (lo + 1)))
      have hend : lo + (Zlength rows + 1) = lo + 1 + Zlength rows := by omega
      simpa only [List.flatten_cons, Zlength_cons, indexed_seg, hend, row_at] using h

theorem full_unflatten
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x n m : Int) (rows : List (List EC.A))
    (hlen : Zlength rows = n) (hrows : Forall (fun row => Zlength row = m) rows)
    (hm : 0 ≤ m) :
    CRules.derivable1 (ArrayLib.full EC x (n * m) rows.flatten)
      (full EC x n m rows) := by
  have h := rows_unflatten EC rows x 0 m hrows hm
  simpa only [row_addr, Int.zero_mul, Int.add_zero, Int.zero_add, hlen] using h

end Array2Lib

end Array2LibCoreSig

end SimpleC.SL.Array2LibCore
