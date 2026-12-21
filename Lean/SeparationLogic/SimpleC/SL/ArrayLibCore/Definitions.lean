import SimpleC.SL.ArrayLibCore.Core

namespace SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib

open AUXLib
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.Mem
open Unifysl.LogicGenerator.demo932

universe u

variable {Arch : SimpleC.SL.CArch.CArchSig}
variable {Endian : SimpleC.SL.CArch.CEndianSig}
variable {CRules : SeparationLogicSig}
variable {DePredSig : DerivedPredSig Arch Endian CRules}
variable {SLibSig : SimpleC.SL.StoreAux.StoreLibSig Arch Endian CRules DePredSig}

abbrev index_addr (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (base i : Int) : addr :=
  base + i * EC.sizeA

abbrev at_ (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (base i : Int) (a : EC.A) : CRules.expr :=
  EC.cell (index_addr EC base i) a

abbrev undef_at (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (base i : Int) : CRules.expr :=
  EC.undef_cell (index_addr EC base i)

def mixed_at (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x : addr) (lo : Int) (a : Option EC.A) : CRules.expr :=
  match a with
  | some v => at_ EC x lo v
  | none => undef_at EC x lo

def seg (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x : addr) (lo hi : Int) (l : List EC.A) : CRules.expr :=
  indexed_seg CRules (at_ EC x) lo hi l

def missing_i (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x : addr) (i lo hi : Int) (l : List EC.A) : CRules.expr :=
  indexed_missing_i CRules (at_ EC x) i lo hi l

def full (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x : addr) (n : Int) (l : List EC.A) : CRules.expr :=
  indexed_full CRules (at_ EC x) n l

def undef_seg (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x : addr) (lo hi : Int) : CRules.expr :=
  indexed_undef_seg CRules (undef_at EC x) lo hi (hi - lo).toNat

def undef_missing_i (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x : addr) (i lo hi : Int) : CRules.expr :=
  indexed_undef_missing_i CRules (undef_at EC x) i lo hi (hi - lo).toNat

def undef_full (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x : addr) (n : Int) : CRules.expr :=
  indexed_undef_full CRules (undef_at EC x) n

def seg_shape (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x : addr) (lo hi : Int) : CRules.expr :=
  indexed_undef_seg CRules
    (fun i => CRules.exp EC.A fun a => at_ EC x i a) lo hi (hi - lo).toNat

def missing_i_shape (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x : addr) (i lo hi : Int) : CRules.expr :=
  indexed_undef_missing_i CRules
    (fun j => CRules.exp EC.A fun a => at_ EC x j a) i lo hi (hi - lo).toNat

def full_shape (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x : addr) (n : Int) : CRules.expr :=
  indexed_undef_full CRules
    (fun i => CRules.exp EC.A fun a => at_ EC x i a) n

def mixed_seg (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x : addr) (lo hi : Int) (l : List (Option EC.A)) : CRules.expr :=
  indexed_seg CRules (mixed_at EC x) lo hi l

def mixed_missing_i (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x : addr) (i lo hi : Int) (l : List (Option EC.A)) : CRules.expr :=
  indexed_missing_i CRules (mixed_at EC x) i lo hi l

def mixed_full (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x : addr) (n : Int) (l : List (Option EC.A)) : CRules.expr :=
  indexed_full CRules (mixed_at EC x) n l

end SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib

namespace SimpleC.SL.ArrayLibCore.ArrayLibCoreSig

open AUXLib

def repeat_Z {A : Type u} (a : A) (n : Int) : List A :=
  List.replicate n.toNat a

theorem repeat_Z_tail {A : Type u} (a : A) (n : Int) (h : n >= 0) :
    repeat_Z a (n + 1) = repeat_Z a n ++ [a] := by
  unfold repeat_Z
  have hcount : (n + 1).toNat = n.toNat + 1 := by omega
  rw [hcount]
  let m := n.toNat
  change List.replicate (m + 1) a = List.replicate m a ++ [a]
  induction m with
  | zero => simp
  | succ m ih =>
      simpa only [List.replicate_succ, List.cons_append] using
        congrArg (List.cons a) ih

def SingleSome {A : Type u} (l : List (Option A)) (n : Int) (a : A) : Prop :=
  Znth n l none = some a ∧
    forall m, 0 <= m ∧ m < Zlength l -> m ≠ n -> Znth m l none = none

end SimpleC.SL.ArrayLibCore.ArrayLibCoreSig
