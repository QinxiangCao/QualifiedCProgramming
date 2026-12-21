import SimpleC.SL.ArrayLibCore
import Lean.Util.CollectAxioms

-- Full public contracts reviewed against Rocq's exact-cell signatures.
-- No at_/undef_at leaf or shift hypothesis occurs in these expected types.
namespace ArrayPublicCellContracts
open AUXLib SimpleC.SL.CArch SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.StoreAux SimpleC.SL.ArrayLibCore.ArrayLibCoreSig
open SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib
variable {Arch : CArchSig} {Endian : CEndianSig} {CRules : SeparationLogicSig}
variable {DePredSig : DerivedPredSig Arch Endian CRules}
variable {SLibSig : StoreLibSig Arch Endian CRules DePredSig}

def mixed_at_to_undef_at_signature :
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) →
    (x lo : Int) →
    (a : Option EC.A) →
    CRules.derivable1 (mixed_at EC x lo a) (EC.undef_cell (x + lo * EC.sizeA)) :=
  @ArrayLib.mixed_at_to_undef_at Arch Endian CRules DePredSig SLibSig

def seg_single_signature :
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) →
    (x lo : Int) →
    (a : EC.A) →
    CRules.derivable1 (EC.cell (x + lo * EC.sizeA) a) (seg EC x lo (lo + 1) [a]) :=
  @ArrayLib.seg_single Arch Endian CRules DePredSig SLibSig

def undef_seg_single_signature :
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) →
    (x lo : Int) →
    CRules.derivable1 (EC.undef_cell (x + lo * EC.sizeA)) (undef_seg EC x lo (lo + 1)) :=
  @ArrayLib.undef_seg_single Arch Endian CRules DePredSig SLibSig

def seg_shape_single_signature :
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) →
    (x lo : Int) →
    (a : EC.A) →
    CRules.derivable1 (EC.cell (x + lo * EC.sizeA) a) (seg_shape EC x lo (lo + 1)) :=
  @ArrayLib.seg_shape_single Arch Endian CRules DePredSig SLibSig

def seg_unfold_signature :
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) →
    (x lo hi : Int) →
    (l : List EC.A) →
    (a : EC.A) →
    CRules.logic_equiv (seg EC x lo hi (a :: l))
      (CRules.sepcon (EC.cell (x + lo * EC.sizeA) a) (seg EC x (lo + 1) hi l)) :=
  @ArrayLib.seg_unfold Arch Endian CRules DePredSig SLibSig

def mixed_seg_unfold_signature :
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) →
    (x lo hi : Int) → (l : List (Option EC.A)) → (a : Option EC.A) →
    CRules.logic_equiv (mixed_seg EC x lo hi (a :: l))
      (CRules.sepcon
        (match a with
        | some v => EC.cell (x + lo * EC.sizeA) v
        | none => EC.undef_cell (x + lo * EC.sizeA))
        (mixed_seg EC x (lo + 1) hi l)) :=
  @ArrayLib.mixed_seg_unfold Arch Endian CRules DePredSig SLibSig

def undef_seg_unfold_signature :
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) →
    (x lo hi : Int) →
    (h : lo < hi) →
    CRules.logic_equiv (undef_seg EC x lo hi)
      (CRules.sepcon (EC.undef_cell (x + lo * EC.sizeA)) (undef_seg EC x (lo + 1) hi)) :=
  @ArrayLib.undef_seg_unfold Arch Endian CRules DePredSig SLibSig

def seg_shape_unfold_signature :
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) →
    (x lo hi : Int) →
    (h : lo < hi) →
    CRules.logic_equiv (seg_shape EC x lo hi)
      (CRules.exp EC.A fun a =>
        CRules.sepcon (EC.cell (x + lo * EC.sizeA) a) (seg_shape EC x (lo + 1) hi)) :=
  @ArrayLib.seg_shape_unfold Arch Endian CRules DePredSig SLibSig

def missing_i_unfold_signature :
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) →
    (x i lo hi : Int) →
    (l : List EC.A) →
    (a : EC.A) →
    CRules.logic_equiv (missing_i EC x i lo hi (a :: l))
      (CRules.orp
        (CRules.andp (CRules.coq_prop (i = lo)) (seg EC x (lo + 1) hi l))
        (CRules.andp (CRules.coq_prop (i > lo))
          (CRules.sepcon (EC.cell (x + lo * EC.sizeA) a)
            (missing_i EC x i (lo + 1) hi l)))) :=
  @ArrayLib.missing_i_unfold Arch Endian CRules DePredSig SLibSig

def undef_missing_i_unfold_signature :
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) →
    (x i lo hi : Int) →
    (h : lo < hi) →
    CRules.logic_equiv (undef_missing_i EC x i lo hi)
      (CRules.orp
        (CRules.andp (CRules.coq_prop (i = lo)) (undef_seg EC x (lo + 1) hi))
        (CRules.andp (CRules.coq_prop (i > lo))
          (CRules.sepcon (EC.undef_cell (x + lo * EC.sizeA))
            (undef_missing_i EC x i (lo + 1) hi)))) :=
  @ArrayLib.undef_missing_i_unfold Arch Endian CRules DePredSig SLibSig

def missing_i_shape_unfold_signature :
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) →
    (x i lo hi : Int) →
    (h : lo < hi) →
    CRules.logic_equiv (missing_i_shape EC x i lo hi)
      (CRules.orp
        (CRules.andp (CRules.coq_prop (i = lo)) (seg_shape EC x (lo + 1) hi))
        (CRules.andp (CRules.coq_prop (i > lo))
          (CRules.sepcon (CRules.exp EC.A fun a => EC.cell (x + lo * EC.sizeA) a)
            (missing_i_shape EC x i (lo + 1) hi)))) :=
  @ArrayLib.missing_i_shape_unfold Arch Endian CRules DePredSig SLibSig

def full_unfold_signature :
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) →
    (x n : Int) →
    (l : List EC.A) →
    (a : EC.A) →
    CRules.logic_equiv (full EC x n (a :: l))
      (CRules.sepcon (EC.cell x a) (seg EC x 1 n l)) :=
  @ArrayLib.full_unfold Arch Endian CRules DePredSig SLibSig

def undef_full_unfold_signature :
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) →
    (x n : Int) →
    (_l : List EC.A) →
    (h : n >= 0) →
    CRules.logic_equiv (undef_full EC x (n + 1))
      (CRules.sepcon (EC.undef_cell x) (undef_seg EC x 1 (n + 1))) :=
  @ArrayLib.undef_full_unfold Arch Endian CRules DePredSig SLibSig

def full_shape_unfold_signature :
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) →
    (x n : Int) →
    (_l : List EC.A) →
    (h : n >= 0) →
    CRules.logic_equiv (full_shape EC x (n + 1))
      (CRules.exp EC.A fun a =>
        CRules.sepcon (EC.cell x a) (seg_shape EC x 1 (n + 1))) :=
  @ArrayLib.full_shape_unfold Arch Endian CRules DePredSig SLibSig

def seg_split_to_missing_i_signature :
    (ES : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) →
    (x lo n m : Int) →
    (l : List ES.A) →
    (a : ES.A) →
    (h : lo <= n ∧ n < m) →
    CRules.derivable1 (seg ES x lo m l)
      (CRules.sepcon (ES.cell (x + n * ES.sizeA) (Znth (n - lo) l a))
        (missing_i ES x n lo m l)) :=
  @ArrayLib.seg_split_to_missing_i Arch Endian CRules DePredSig SLibSig

def full_split_to_missing_i_signature :
    (ES : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) →
    (x n m : Int) →
    (l : List ES.A) →
    (a : ES.A) →
    (h : 0 <= n ∧ n < m) →
    CRules.derivable1 (full ES x m l)
      (CRules.sepcon (ES.cell (x + n * ES.sizeA) (Znth n l a))
        (missing_i ES x n 0 m l)) :=
  @ArrayLib.full_split_to_missing_i Arch Endian CRules DePredSig SLibSig

def missing_i_merge_to_seg_signature :
    (ES : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) →
    (x lo n m : Int) →
    (a : ES.A) →
    (l : List ES.A) →
    (h : lo <= n ∧ n < m) →
    CRules.derivable1
      (CRules.sepcon (ES.cell (x + n * ES.sizeA) a) (missing_i ES x n lo m l))
      (seg ES x lo m (replace_Znth (n - lo) a l)) :=
  @ArrayLib.missing_i_merge_to_seg Arch Endian CRules DePredSig SLibSig

def missing_i_merge_to_full_signature :
    (ES : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) →
    (x n m : Int) →
    (a : ES.A) →
    (l : List ES.A) →
    (h : 0 <= n ∧ n < m) →
    CRules.derivable1
      (CRules.sepcon (ES.cell (x + n * ES.sizeA) a) (missing_i ES x n 0 m l))
      (full ES x m (replace_Znth n a l)) :=
  @ArrayLib.missing_i_merge_to_full Arch Endian CRules DePredSig SLibSig

def undef_seg_split_to_undef_missing_i_signature :
    (ES : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) →
    (x lo n m : Int) →
    (h : lo <= n ∧ n < m) →
    CRules.derivable1 (undef_seg ES x lo m)
      (CRules.sepcon (ES.undef_cell (x + n * ES.sizeA)) (undef_missing_i ES x n lo m)) :=
  @ArrayLib.undef_seg_split_to_undef_missing_i Arch Endian CRules DePredSig SLibSig

def undef_full_split_to_undef_missing_i_signature :
    (ES : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) →
    (x n m : Int) →
    (h : 0 <= n ∧ n < m) →
    CRules.derivable1 (undef_full ES x m)
      (CRules.sepcon (ES.undef_cell (x + n * ES.sizeA)) (undef_missing_i ES x n 0 m)) :=
  @ArrayLib.undef_full_split_to_undef_missing_i Arch Endian CRules DePredSig SLibSig

def undef_missing_i_merge_to_undef_seg_signature :
    (ES : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) →
    (x lo n m : Int) →
    (h : lo <= n ∧ n < m) →
    CRules.derivable1
      (CRules.sepcon (ES.undef_cell (x + n * ES.sizeA)) (undef_missing_i ES x n lo m))
      (undef_seg ES x lo m) :=
  @ArrayLib.undef_missing_i_merge_to_undef_seg Arch Endian CRules DePredSig SLibSig

def undef_missing_i_merge_to_undef_full_signature :
    (ES : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) →
    (x n m : Int) →
    (h : 0 <= n ∧ n < m) →
    CRules.derivable1
      (CRules.sepcon (ES.undef_cell (x + n * ES.sizeA)) (undef_missing_i ES x n 0 m))
      (undef_full ES x m) :=
  @ArrayLib.undef_missing_i_merge_to_undef_full Arch Endian CRules DePredSig SLibSig

def mixed_seg_split_to_undef_missing_i_signature :
    (ES : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) →
    (x lo n m : Int) →
    (l : List (Option ES.A)) →
    (h : lo <= n ∧ n < m) →
    CRules.derivable1 (mixed_seg ES x lo m l)
      (CRules.sepcon (ES.undef_cell (x + n * ES.sizeA)) (undef_missing_i ES x n lo m)) :=
  @ArrayLib.mixed_seg_split_to_undef_missing_i Arch Endian CRules DePredSig SLibSig

def mixed_full_split_to_undef_missing_i_signature :
    (ES : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) →
    (x n m : Int) →
    (l : List (Option ES.A)) →
    (h : 0 <= n ∧ n < m) →
    CRules.derivable1 (mixed_full ES x m l)
      (CRules.sepcon (ES.undef_cell (x + n * ES.sizeA)) (undef_missing_i ES x n 0 m)) :=
  @ArrayLib.mixed_full_split_to_undef_missing_i Arch Endian CRules DePredSig SLibSig

def seg_shape_split_to_missing_i_shape_signature :
    (ES : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) →
    (x lo n m : Int) →
    (h : lo <= n ∧ n < m) →
    CRules.derivable1 (seg_shape ES x lo m)
      (CRules.exp ES.A fun a =>
        CRules.sepcon (ES.cell (x + n * ES.sizeA) a) (missing_i_shape ES x n lo m)) :=
  @ArrayLib.seg_shape_split_to_missing_i_shape Arch Endian CRules DePredSig SLibSig

def full_shape_split_to_missing_i_shape_signature :
    (ES : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) →
    (x n m : Int) →
    (h : 0 <= n ∧ n < m) →
    CRules.derivable1 (full_shape ES x m)
      (CRules.exp ES.A fun a =>
        CRules.sepcon (ES.cell (x + n * ES.sizeA) a) (missing_i_shape ES x n 0 m)) :=
  @ArrayLib.full_shape_split_to_missing_i_shape Arch Endian CRules DePredSig SLibSig

def missing_i_shape_merge_to_seg_shape_signature :
    (ES : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) →
    (x lo n m : Int) →
    (a : ES.A) →
    (h : lo <= n ∧ n < m) →
    CRules.derivable1
      (CRules.sepcon (ES.cell (x + n * ES.sizeA) a) (missing_i_shape ES x n lo m))
      (seg_shape ES x lo m) :=
  @ArrayLib.missing_i_shape_merge_to_seg_shape Arch Endian CRules DePredSig SLibSig

def missing_i_shape_merge_to_full_shape_signature :
    (ES : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) →
    (x n m : Int) →
    (a : ES.A) →
    (h : 0 <= n ∧ n < m) →
    CRules.derivable1
      (CRules.sepcon (ES.cell (x + n * ES.sizeA) a) (missing_i_shape ES x n 0 m))
      (full_shape ES x m) :=
  @ArrayLib.missing_i_shape_merge_to_full_shape Arch Endian CRules DePredSig SLibSig

def indexed_merge_signature :
    (R : SeparationLogicSig) → (A : Type) → (P : Int → A → R.expr) →
    (i n : Int) → (a : A) → (l : List A) → (0 ≤ i ∧ i < n) →
    R.derivable1 (R.sepcon (P i a) (indexed_missing_i R P i 0 n l))
      (indexed_full R P n (replace_Znth i a l)) :=
  @SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.indexed_missing_i_merge_to_full

end ArrayPublicCellContracts

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut count := 0
  for (name, _) in env.constants.toList do
    if name.getPrefix == `ArrayPublicCellContracts then
      count := count + 1
      for ax in ← collectAxioms name do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on unexpected axiom {ax}"
  unless count = 29 do throwError "expected 28 cell contracts and one indexed merge contract, found {count}"
