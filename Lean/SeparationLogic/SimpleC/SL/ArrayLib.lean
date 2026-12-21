import SimpleC.SL.ArrayLibCore

namespace SimpleC.SL.ArrayLib

open SimpleC.SL.ArrayLibCore
open SimpleC.SL.ArrayLibCore.ArrayLibCoreSig
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CArch
open SimpleC.SL.CNotation
open SimpleC.SL.FloatLib
open SimpleC.SL.Mem
open SimpleC.SL.StoreAux
open SimpleC.SL.StoreAux.StoreLibSig
open Unifysl.LogicGenerator.demo932

structure ArrayLibSig
    (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig)
    extends ArrayLibCoreSig Arch Endian CRules DePredSig SLibSig where

namespace ArrayLibSig

def canonical (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    ArrayLibSig Arch Endian CRules DePredSig SLibSig :=
  ⟨ArrayLibCoreSig.canonical Arch Endian CRules DePredSig SLibSig⟩

-- An element cell owns exactly its given address. Index arithmetic and shift
-- laws belong to ArrayLibCore, not to concrete element implementations.
private abbrev mkElementCell {A : Type}
    (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig)
    (size : Int)
    (store : SimpleC.SL.Mem.addr -> A -> CRules.expr)
    (undefstore : SimpleC.SL.Mem.addr -> CRules.expr)
    (hforget : forall p a, CRules.derivable1 (store p a) (undefstore p))
    (hstoreAlign : forall p a,
      CRules.derivable1 (store p a) (store_align_n Arch CRules size))
    (hundefAlign : forall p,
      CRules.derivable1 (undefstore p) (store_align_n Arch CRules size)) :
    ELEMENT_CELL Arch Endian CRules DePredSig SLibSig where
  A := A
  sizeA := size
  cell := store
  undef_cell := undefstore
  cell_to_undef := hforget
  cell_to_align := hstoreAlign
  undef_cell_to_align := hundefAlign

private theorem store_align4_as_align
    (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig) (p a size blocks : Int)
    (hsize : size = 4 * blocks)
    (hstore : CRules.derivable1 (store_int Arch Endian CRules p a)
      (store_align4_n Arch CRules blocks)) :
    CRules.derivable1 (store_int Arch Endian CRules p a) (store_align_n Arch CRules size) := by
  have h := CRules.toContext.derivable1_trans _ _ _ hstore
    (store_align4_to_store_align (Arch := Arch) CRules blocks)
  rw [hsize]
  exact h

private theorem undef_align4_as_align
    (Arch : CArchSig) (CRules : SeparationLogicSig)
    (P : CRules.expr) (size blocks : Int)
    (hsize : size = 4 * blocks)
    (hstore : CRules.derivable1 P (store_align4_n Arch CRules blocks)) :
    CRules.derivable1 P (store_align_n Arch CRules size) := by
  have h := CRules.toContext.derivable1_trans _ _ _ hstore
    (store_align4_to_store_align (Arch := Arch) CRules blocks)
  rw [hsize]
  exact h

noncomputable abbrev StoreBoolAsElement (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    ELEMENT_CELL Arch Endian CRules DePredSig SLibSig :=
  mkElementCell Arch Endian CRules DePredSig SLibSig
    1
    (store_bool Arch CRules) (undef_store_bool Arch CRules)
    (store_bool_undef_store_bool (Arch := Arch) CRules)
    (by intro p a; simpa using store_bool_align CRules p a)
    (by intro p; simpa using undef_store_bool_align CRules p)

noncomputable abbrev StoreCharAsElement (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    ELEMENT_CELL Arch Endian CRules DePredSig SLibSig :=
  mkElementCell Arch Endian CRules DePredSig SLibSig
    1
    (store_char Arch Endian CRules) (undef_store_char Arch CRules)
    (store_char_undef_store_char (Arch := Arch) CRules)
    (by intro p a; simpa using store_char_align CRules p a)
    (by intro p; simpa using undef_store_char_align CRules p)

noncomputable abbrev StoreUCharAsElement (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    ELEMENT_CELL Arch Endian CRules DePredSig SLibSig :=
  mkElementCell Arch Endian CRules DePredSig SLibSig
    1
    (store_uchar Arch Endian CRules) (undef_store_uchar Arch CRules)
    (store_uchar_undef_store_uchar (Arch := Arch) CRules)
    (by intro p a; simpa using store_uchar_align CRules p a)
    (by intro p; simpa using undef_store_uchar_align CRules p)

noncomputable abbrev StoreShortAsElement (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    ELEMENT_CELL Arch Endian CRules DePredSig SLibSig :=
  mkElementCell Arch Endian CRules DePredSig SLibSig
    2
    (store_short Arch Endian CRules) (undef_store_short Arch CRules)
    (store_short_undef_store_short (Arch := Arch) (Endian := Endian) CRules)
    (by intro p a; simpa using store_short_align CRules p a)
    (by intro p; simpa using undef_store_short_align CRules p)

noncomputable abbrev StoreUShortAsElement (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    ELEMENT_CELL Arch Endian CRules DePredSig SLibSig :=
  mkElementCell Arch Endian CRules DePredSig SLibSig
    2
    (store_ushort Arch Endian CRules) (undef_store_ushort Arch CRules)
    (store_ushort_undef_store_ushort (Arch := Arch) (Endian := Endian) CRules)
    (by intro p a; simpa using store_ushort_align CRules p a)
    (by intro p; simpa using undef_store_ushort_align CRules p)

noncomputable abbrev StoreIntAsElement (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    ELEMENT_CELL Arch Endian CRules DePredSig SLibSig :=
  mkElementCell Arch Endian CRules DePredSig SLibSig
    4
    (store_int Arch Endian CRules) (undef_store_int Arch CRules)
    (store_int_undef_store_int (Arch := Arch) (Endian := Endian) CRules)
    (by
      intro p a
      apply undef_align4_as_align Arch CRules (store_int Arch Endian CRules p a) _ 1
      · decide
      · exact store_int_align4 CRules p a)
    (by
      intro p
      apply undef_align4_as_align Arch CRules (undef_store_int Arch CRules p) _ 1
      · decide
      · exact undef_store_int_align4 CRules p)

noncomputable abbrev StoreUIntAsElement (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    ELEMENT_CELL Arch Endian CRules DePredSig SLibSig :=
  mkElementCell Arch Endian CRules DePredSig SLibSig
    4
    (store_uint Arch Endian CRules) (undef_store_uint Arch CRules)
    (store_uint_undef_store_uint (Arch := Arch) (Endian := Endian) CRules)
    (by
      intro p a
      apply undef_align4_as_align Arch CRules (store_uint Arch Endian CRules p a) _ 1
      · decide
      · exact store_uint_align4 CRules p a)
    (by
      intro p
      apply undef_align4_as_align Arch CRules (undef_store_uint Arch CRules p) _ 1
      · decide
      · exact undef_store_uint_align4 CRules p)

noncomputable abbrev StoreInt64AsElement (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    ELEMENT_CELL Arch Endian CRules DePredSig SLibSig :=
  mkElementCell Arch Endian CRules DePredSig SLibSig
    8
    (store_int64 Arch Endian CRules) (undef_store_int64 Arch CRules)
    (store_int64_undef_store_int64 (Arch := Arch) (Endian := Endian) CRules)
    (by
      intro p a
      apply undef_align4_as_align Arch CRules (store_int64 Arch Endian CRules p a) _ 2
      · decide
      · exact store_int64_align4 CRules p a)
    (by
      intro p
      apply undef_align4_as_align Arch CRules (undef_store_int64 Arch CRules p) _ 2
      · decide
      · exact undef_store_int64_align4 CRules p)

noncomputable abbrev StoreUInt64AsElement (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    ELEMENT_CELL Arch Endian CRules DePredSig SLibSig :=
  mkElementCell Arch Endian CRules DePredSig SLibSig
    8
    (store_uint64 Arch Endian CRules) (undef_store_uint64 Arch CRules)
    (store_uint64_undef_store_uint64 (Arch := Arch) (Endian := Endian) CRules)
    (by
      intro p a
      apply undef_align4_as_align Arch CRules (store_uint64 Arch Endian CRules p a) _ 2
      · decide
      · exact store_uint64_align4 CRules p a)
    (by
      intro p
      apply undef_align4_as_align Arch CRules (undef_store_uint64 Arch CRules p) _ 2
      · decide
      · exact undef_store_uint64_align4 CRules p)

noncomputable abbrev StoreInt128AsElement (Arch : CArchSig) (Endian : CEndianSig)
    (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    ELEMENT_CELL Arch Endian CRules DePredSig SLibSig :=
  mkElementCell Arch Endian CRules DePredSig SLibSig
    16
    (store_int128 Arch Endian CRules) (undef_store_int128 Arch CRules)
    (store_int128_undef_store_int128 (Arch := Arch) (Endian := Endian) CRules)
    (by
      intro p a
      simpa using
        store_int128_align (Arch := Arch) (Endian := Endian) CRules p a)
    (by
      intro p
      simpa using
        undef_store_int128_align (Arch := Arch) CRules p)

noncomputable abbrev StoreUInt128AsElement (Arch : CArchSig) (Endian : CEndianSig)
    (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    ELEMENT_CELL Arch Endian CRules DePredSig SLibSig :=
  mkElementCell Arch Endian CRules DePredSig SLibSig
    16
    (store_uint128 Arch Endian CRules) (undef_store_uint128 Arch CRules)
    (store_uint128_undef_store_uint128 (Arch := Arch) (Endian := Endian) CRules)
    (by
      intro p a
      simpa using
        store_uint128_align (Arch := Arch) (Endian := Endian) CRules p a)
    (by
      intro p
      simpa using
        undef_store_uint128_align (Arch := Arch) CRules p)

noncomputable abbrev StorePtrAsElement (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    ELEMENT_CELL Arch Endian CRules DePredSig SLibSig :=
  mkElementCell Arch Endian CRules DePredSig SLibSig
    Arch.ptr_size_Z
    (store_ptr Arch Endian CRules) (undef_store_ptr Arch CRules)
    (store_ptr_undef_store_ptr (Arch := Arch) (Endian := Endian) CRules)
    (store_ptr_align (Arch := Arch) (Endian := Endian) CRules)
    (undef_store_ptr_align (Arch := Arch) CRules)

noncomputable abbrev StoreFloatAsElement (Arch : CArchSig) (Endian : CEndianSig)
    (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    ELEMENT_CELL Arch Endian CRules DePredSig SLibSig :=
  mkElementCell Arch Endian CRules DePredSig SLibSig
    4
    (store_float Arch Endian CRules) (undef_store_float Arch CRules)
    (store_float_undef_store_float (Arch := Arch) (Endian := Endian) CRules)
    (by
      intro p a
      simpa using
        store_float_align (Arch := Arch) (Endian := Endian) CRules p a)
    (by
      intro p
      apply undef_align4_as_align Arch CRules (undef_store_float Arch CRules p) _ 1
      · decide
      · exact undef_store_float_align4 (Arch := Arch) CRules p)

noncomputable abbrev StoreDoubleAsElement (Arch : CArchSig) (Endian : CEndianSig)
    (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    ELEMENT_CELL Arch Endian CRules DePredSig SLibSig :=
  mkElementCell Arch Endian CRules DePredSig SLibSig
    8
    (store_double Arch Endian CRules) (undef_store_double Arch CRules)
    (store_double_undef_store_double (Arch := Arch) (Endian := Endian) CRules)
    (by
      intro p a
      simpa using
        store_double_align (Arch := Arch) (Endian := Endian) CRules p a)
    (by
      intro p
      apply undef_align4_as_align Arch CRules (undef_store_double Arch CRules p) _ 2
      · decide
      · exact undef_store_double_align4 (Arch := Arch) CRules p)

noncomputable abbrev StoreLongDoubleAsElement (Arch : CArchSig) (Endian : CEndianSig)
    (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    ELEMENT_CELL Arch Endian CRules DePredSig SLibSig :=
  mkElementCell Arch Endian CRules DePredSig SLibSig
    16
    (store_long_double Arch Endian CRules) (undef_store_long_double Arch CRules)
    (store_long_double_undef_store_long_double (Arch := Arch) (Endian := Endian) CRules)
    (by
      intro p a
      simpa using
        store_long_double_align (Arch := Arch) (Endian := Endian) CRules p a)
    (by
      intro p
      simpa using
        undef_store_long_double_align (Arch := Arch) CRules p)

noncomputable abbrev StoreFiniteFloatAsElement (Arch : CArchSig) (Endian : CEndianSig)
    (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    ELEMENT_CELL Arch Endian CRules DePredSig SLibSig :=
  mkElementCell Arch Endian CRules DePredSig SLibSig
    4
    (store_finite_float Arch Endian CRules) (undef_store_finite_float Arch CRules)
    (store_finite_float_undef_store_finite_float (Arch := Arch) (Endian := Endian) CRules)
    (by
      intro p a
      simpa using
        store_finite_float_align (Arch := Arch) (Endian := Endian) CRules p a)
    (by
      intro p
      apply undef_align4_as_align Arch CRules (undef_store_finite_float Arch CRules p) _ 1
      · decide
      · exact undef_store_float_align4 (Arch := Arch) CRules p)

noncomputable abbrev StoreFiniteDoubleAsElement (Arch : CArchSig) (Endian : CEndianSig)
    (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    ELEMENT_CELL Arch Endian CRules DePredSig SLibSig :=
  mkElementCell Arch Endian CRules DePredSig SLibSig
    8
    (store_finite_double Arch Endian CRules) (undef_store_finite_double Arch CRules)
    (store_finite_double_undef_store_finite_double (Arch := Arch) (Endian := Endian) CRules)
    (by
      intro p a
      simpa using
        store_finite_double_align (Arch := Arch) (Endian := Endian) CRules p a)
    (by
      intro p
      apply undef_align4_as_align Arch CRules (undef_store_finite_double Arch CRules p) _ 2
      · decide
      · exact undef_store_double_align4 (Arch := Arch) CRules p)

noncomputable abbrev StoreFiniteLongDoubleAsElement (Arch : CArchSig)
    (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    ELEMENT_CELL Arch Endian CRules DePredSig SLibSig :=
  mkElementCell Arch Endian CRules DePredSig SLibSig
    16
    (store_finite_long_double Arch Endian CRules)
    (undef_store_finite_long_double Arch CRules)
    (store_finite_long_double_undef_store_finite_long_double
      (Arch := Arch) (Endian := Endian) CRules)
    (by
      intro p a
      simpa using
        store_finite_long_double_align (Arch := Arch) (Endian := Endian) CRules p a)
    (by
      intro p
      simpa using
        undef_store_long_double_align (Arch := Arch) CRules p)

-- Concrete size facts are definition-derived, not element-interface axioms.
theorem StoreBoolAsElement_sizeA_eq
    (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    (StoreBoolAsElement Arch Endian CRules DePredSig SLibSig).sizeA = 1 := rfl

theorem StoreCharAsElement_sizeA_eq
    (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    (StoreCharAsElement Arch Endian CRules DePredSig SLibSig).sizeA = 1 := rfl

theorem StoreUCharAsElement_sizeA_eq
    (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    (StoreUCharAsElement Arch Endian CRules DePredSig SLibSig).sizeA = 1 := rfl

theorem StoreShortAsElement_sizeA_eq
    (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    (StoreShortAsElement Arch Endian CRules DePredSig SLibSig).sizeA = 2 := rfl

theorem StoreUShortAsElement_sizeA_eq
    (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    (StoreUShortAsElement Arch Endian CRules DePredSig SLibSig).sizeA = 2 := rfl

theorem StoreIntAsElement_sizeA_eq
    (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    (StoreIntAsElement Arch Endian CRules DePredSig SLibSig).sizeA = 4 := rfl

theorem StoreUIntAsElement_sizeA_eq
    (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    (StoreUIntAsElement Arch Endian CRules DePredSig SLibSig).sizeA = 4 := rfl

theorem StoreInt64AsElement_sizeA_eq
    (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    (StoreInt64AsElement Arch Endian CRules DePredSig SLibSig).sizeA = 8 := rfl

theorem StoreUInt64AsElement_sizeA_eq
    (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    (StoreUInt64AsElement Arch Endian CRules DePredSig SLibSig).sizeA = 8 := rfl

theorem StoreInt128AsElement_sizeA_eq
    (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    (StoreInt128AsElement Arch Endian CRules DePredSig SLibSig).sizeA = 16 := rfl

theorem StoreUInt128AsElement_sizeA_eq
    (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    (StoreUInt128AsElement Arch Endian CRules DePredSig SLibSig).sizeA = 16 := rfl

theorem StorePtrAsElement_sizeA_eq
    (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    (StorePtrAsElement Arch Endian CRules DePredSig SLibSig).sizeA = Arch.ptr_size_Z := rfl

theorem StoreFloatAsElement_sizeA_eq
    (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    (StoreFloatAsElement Arch Endian CRules DePredSig SLibSig).sizeA = 4 := rfl

theorem StoreDoubleAsElement_sizeA_eq
    (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    (StoreDoubleAsElement Arch Endian CRules DePredSig SLibSig).sizeA = 8 := rfl

theorem StoreLongDoubleAsElement_sizeA_eq
    (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    (StoreLongDoubleAsElement Arch Endian CRules DePredSig SLibSig).sizeA = 16 := rfl

theorem StoreFiniteFloatAsElement_sizeA_eq
    (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    (StoreFiniteFloatAsElement Arch Endian CRules DePredSig SLibSig).sizeA = 4 := rfl

theorem StoreFiniteDoubleAsElement_sizeA_eq
    (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    (StoreFiniteDoubleAsElement Arch Endian CRules DePredSig SLibSig).sizeA = 8 := rfl

theorem StoreFiniteLongDoubleAsElement_sizeA_eq
    (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    (StoreFiniteLongDoubleAsElement Arch Endian CRules DePredSig SLibSig).sizeA = 16 := rfl

structure ArrayFacade (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) where
  elementCell : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig

noncomputable abbrev BoolArray (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    ArrayFacade Arch Endian CRules DePredSig SLibSig :=
  ⟨StoreBoolAsElement Arch Endian CRules DePredSig SLibSig⟩

noncomputable abbrev CharArray (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    ArrayFacade Arch Endian CRules DePredSig SLibSig :=
  ⟨StoreCharAsElement Arch Endian CRules DePredSig SLibSig⟩

noncomputable abbrev UCharArray (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    ArrayFacade Arch Endian CRules DePredSig SLibSig :=
  ⟨StoreUCharAsElement Arch Endian CRules DePredSig SLibSig⟩

noncomputable abbrev ShortArray (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    ArrayFacade Arch Endian CRules DePredSig SLibSig :=
  ⟨StoreShortAsElement Arch Endian CRules DePredSig SLibSig⟩

noncomputable abbrev UShortArray (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    ArrayFacade Arch Endian CRules DePredSig SLibSig :=
  ⟨StoreUShortAsElement Arch Endian CRules DePredSig SLibSig⟩

noncomputable abbrev IntArray (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    ArrayFacade Arch Endian CRules DePredSig SLibSig :=
  ⟨StoreIntAsElement Arch Endian CRules DePredSig SLibSig⟩

noncomputable abbrev UIntArray (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    ArrayFacade Arch Endian CRules DePredSig SLibSig :=
  ⟨StoreUIntAsElement Arch Endian CRules DePredSig SLibSig⟩

noncomputable abbrev Int64Array (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    ArrayFacade Arch Endian CRules DePredSig SLibSig :=
  ⟨StoreInt64AsElement Arch Endian CRules DePredSig SLibSig⟩

noncomputable abbrev UInt64Array (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    ArrayFacade Arch Endian CRules DePredSig SLibSig :=
  ⟨StoreUInt64AsElement Arch Endian CRules DePredSig SLibSig⟩

noncomputable abbrev Int128Array (Arch : CArchSig) (Endian : CEndianSig)
    (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    ArrayFacade Arch Endian CRules DePredSig SLibSig :=
  ⟨StoreInt128AsElement Arch Endian CRules DePredSig SLibSig⟩

noncomputable abbrev UInt128Array (Arch : CArchSig) (Endian : CEndianSig)
    (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    ArrayFacade Arch Endian CRules DePredSig SLibSig :=
  ⟨StoreUInt128AsElement Arch Endian CRules DePredSig SLibSig⟩

noncomputable abbrev PtrArray (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    ArrayFacade Arch Endian CRules DePredSig SLibSig :=
  ⟨StorePtrAsElement Arch Endian CRules DePredSig SLibSig⟩

noncomputable abbrev FloatArray (Arch : CArchSig) (Endian : CEndianSig)
    (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    ArrayFacade Arch Endian CRules DePredSig SLibSig :=
  ⟨StoreFloatAsElement Arch Endian CRules DePredSig SLibSig⟩

noncomputable abbrev DoubleArray (Arch : CArchSig) (Endian : CEndianSig)
    (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    ArrayFacade Arch Endian CRules DePredSig SLibSig :=
  ⟨StoreDoubleAsElement Arch Endian CRules DePredSig SLibSig⟩

noncomputable abbrev LongDoubleArray (Arch : CArchSig) (Endian : CEndianSig)
    (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    ArrayFacade Arch Endian CRules DePredSig SLibSig :=
  ⟨StoreLongDoubleAsElement Arch Endian CRules DePredSig SLibSig⟩

noncomputable abbrev FiniteFloatArray (Arch : CArchSig) (Endian : CEndianSig)
    (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    ArrayFacade Arch Endian CRules DePredSig SLibSig :=
  ⟨StoreFiniteFloatAsElement Arch Endian CRules DePredSig SLibSig⟩

noncomputable abbrev FiniteDoubleArray (Arch : CArchSig) (Endian : CEndianSig)
    (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    ArrayFacade Arch Endian CRules DePredSig SLibSig :=
  ⟨StoreFiniteDoubleAsElement Arch Endian CRules DePredSig SLibSig⟩

noncomputable abbrev FiniteLongDoubleArray (Arch : CArchSig) (Endian : CEndianSig)
    (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreLibSig Arch Endian CRules DePredSig) :
    ArrayFacade Arch Endian CRules DePredSig SLibSig :=
  ⟨StoreFiniteLongDoubleAsElement Arch Endian CRules DePredSig SLibSig⟩


namespace ArrayFacade

variable {Arch : CArchSig} {Endian : CEndianSig}
variable {CRules : SeparationLogicSig}
variable {DePredSig : DerivedPredSig Arch Endian CRules}
variable {SLibSig : StoreLibSig Arch Endian CRules DePredSig}

abbrev A (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  self.elementCell.A

abbrev sizeA (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  self.elementCell.sizeA

abbrev cell (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  self.elementCell.cell

abbrev undef_cell (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  self.elementCell.undef_cell

abbrev cell_to_undef (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  self.elementCell.cell_to_undef

abbrev cell_to_align (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  self.elementCell.cell_to_align

abbrev undef_cell_to_align (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  self.elementCell.undef_cell_to_align

abbrev index_addr (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.index_addr self.elementCell

abbrev at_ (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.at_ self.elementCell

abbrev undef_at (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.undef_at self.elementCell

abbrev full_snoc (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.full_snoc self.elementCell

abbrev missing_i_replace_same (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.missing_i_replace_same self.elementCell

abbrev at_addr (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.at_addr self.elementCell

abbrev undef_at_addr (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.undef_at_addr self.elementCell

abbrev at_zero (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.at_zero self.elementCell

abbrev undef_at_zero (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.undef_at_zero self.elementCell

abbrev at_shift (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.at_shift self.elementCell

abbrev undef_at_shift (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.undef_at_shift self.elementCell

abbrev mixed_at (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_at self.elementCell

abbrev seg (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.seg self.elementCell

abbrev missing_i (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.missing_i self.elementCell

abbrev full (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.full self.elementCell

abbrev undef_seg (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.undef_seg self.elementCell

abbrev undef_missing_i (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.undef_missing_i self.elementCell

abbrev undef_full (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.undef_full self.elementCell

abbrev seg_shape (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.seg_shape self.elementCell

abbrev missing_i_shape (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.missing_i_shape self.elementCell

abbrev full_shape (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.full_shape self.elementCell

abbrev mixed_seg (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_seg self.elementCell

abbrev mixed_missing_i (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_missing_i self.elementCell

abbrev mixed_full (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_full self.elementCell

abbrev seg_split_to_missing_i (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.seg_split_to_missing_i self.elementCell

abbrev full_split_to_missing_i (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.full_split_to_missing_i self.elementCell

abbrev mixed_seg_split_to_mixed_missing_i (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_seg_split_to_mixed_missing_i self.elementCell

abbrev mixed_full_split_to_mixed_missing_i (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_full_split_to_mixed_missing_i self.elementCell

abbrev missing_i_merge_to_seg (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.missing_i_merge_to_seg self.elementCell

abbrev missing_i_merge_to_full (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.missing_i_merge_to_full self.elementCell

abbrev mixed_missing_i_merge_to_mixed_seg (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_missing_i_merge_to_mixed_seg self.elementCell

abbrev mixed_missing_i_merge_to_mixed_full (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_missing_i_merge_to_mixed_full self.elementCell

abbrev undef_seg_split_to_undef_missing_i (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.undef_seg_split_to_undef_missing_i self.elementCell

abbrev undef_full_split_to_undef_missing_i (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.undef_full_split_to_undef_missing_i self.elementCell

abbrev undef_missing_i_merge_to_undef_seg (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.undef_missing_i_merge_to_undef_seg self.elementCell

abbrev undef_missing_i_merge_to_undef_full (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.undef_missing_i_merge_to_undef_full self.elementCell

abbrev mixed_seg_split_to_undef_missing_i (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_seg_split_to_undef_missing_i self.elementCell

abbrev mixed_full_split_to_undef_missing_i (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_full_split_to_undef_missing_i self.elementCell

abbrev mixed_missing_i_merge_to_undef_seg (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_missing_i_merge_to_undef_seg self.elementCell

abbrev mixed_missing_i_merge_to_undef_full (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_missing_i_merge_to_undef_full self.elementCell

abbrev seg_shape_split_to_missing_i_shape (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.seg_shape_split_to_missing_i_shape self.elementCell

abbrev full_shape_split_to_missing_i_shape (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.full_shape_split_to_missing_i_shape self.elementCell

abbrev missing_i_shape_merge_to_seg_shape (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.missing_i_shape_merge_to_seg_shape self.elementCell

abbrev missing_i_shape_merge_to_full_shape (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.missing_i_shape_merge_to_full_shape self.elementCell

abbrev seg_split_to_seg (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.seg_split_to_seg self.elementCell

abbrev mixed_seg_split_to_mixed_seg (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_seg_split_to_mixed_seg self.elementCell

abbrev undef_seg_split_to_undef_seg (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.undef_seg_split_to_undef_seg self.elementCell

abbrev seg_shape_split_to_seg_shape (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.seg_shape_split_to_seg_shape self.elementCell

abbrev full_split_to_seg (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.full_split_to_seg self.elementCell

abbrev mixed_full_split_to_mixed_seg (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_full_split_to_mixed_seg self.elementCell

abbrev full_split_to_full (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.full_split_to_full self.elementCell

abbrev mixed_full_split_to_mixed_full (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_full_split_to_mixed_full self.elementCell

abbrev undef_full_split_to_undef_seg (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.undef_full_split_to_undef_seg self.elementCell

abbrev undef_full_split_to_undef_full (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.undef_full_split_to_undef_full self.elementCell

abbrev full_shape_split_to_seg_shape (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.full_shape_split_to_seg_shape self.elementCell

abbrev full_shape_split_to_full_shape (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.full_shape_split_to_full_shape self.elementCell

abbrev seg_merge_to_seg (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.seg_merge_to_seg self.elementCell

abbrev mixed_seg_merge_to_mixed_seg (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_seg_merge_to_mixed_seg self.elementCell

abbrev undef_seg_merge_to_undef_seg (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.undef_seg_merge_to_undef_seg self.elementCell

abbrev seg_shape_merge_to_seg_shape (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.seg_shape_merge_to_seg_shape self.elementCell

abbrev seg_merge_to_full (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.seg_merge_to_full self.elementCell

abbrev mixed_seg_merge_to_mixed_full (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_seg_merge_to_mixed_full self.elementCell

abbrev undef_seg_merge_to_undef_full (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.undef_seg_merge_to_undef_full self.elementCell

abbrev seg_shape_merge_to_full_shape (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.seg_shape_merge_to_full_shape self.elementCell

abbrev full_merge_to_full (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.full_merge_to_full self.elementCell

abbrev mixed_full_merge_to_mixed_full (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_full_merge_to_mixed_full self.elementCell

abbrev undef_full_merge_to_undef_full (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.undef_full_merge_to_undef_full self.elementCell

abbrev full_shape_merge_to_full_shape (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.full_shape_merge_to_full_shape self.elementCell

abbrev full_to_seg (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.full_to_seg self.elementCell

abbrev undef_full_to_undef_seg (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.undef_full_to_undef_seg self.elementCell

abbrev full_shape_to_seg_shape (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.full_shape_to_seg_shape self.elementCell

abbrev mixed_full_to_mixed_seg (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_full_to_mixed_seg self.elementCell

abbrev seg_to_mixed_seg (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.seg_to_mixed_seg self.elementCell

abbrev full_to_mixed_seg (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.full_to_mixed_seg self.elementCell

abbrev mixed_seg_to_seg (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_seg_to_seg self.elementCell

abbrev missing_i_to_mixed_missing_i (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.missing_i_to_mixed_missing_i self.elementCell

abbrev mixed_missing_i_to_missing_i (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_missing_i_to_missing_i self.elementCell

abbrev undef_seg_to_mixed_seg (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.undef_seg_to_mixed_seg self.elementCell

abbrev undef_full_to_mixed_seg (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.undef_full_to_mixed_seg self.elementCell

abbrev seg_shift (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.seg_shift self.elementCell

abbrev mixed_seg_shift (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_seg_shift self.elementCell

abbrev seg_0_shift (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.seg_0_shift self.elementCell

abbrev mixed_seg_0_shift (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_seg_0_shift self.elementCell

abbrev undef_seg_shift (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.undef_seg_shift self.elementCell

abbrev undef_seg_0_shift (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.undef_seg_0_shift self.elementCell

abbrev seg_shape_shift (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.seg_shape_shift self.elementCell

abbrev seg_shape_0_shift (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.seg_shape_0_shift self.elementCell

abbrev seg_to_full (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.seg_to_full self.elementCell

abbrev mixed_seg_to_mixed_full (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_seg_to_mixed_full self.elementCell

abbrev mixed_full_to_full (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_full_to_full self.elementCell

abbrev full_to_mixed_full (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.full_to_mixed_full self.elementCell

abbrev undef_full_to_mixed_full (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.undef_full_to_mixed_full self.elementCell

abbrev seg_to_undef_seg (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.seg_to_undef_seg self.elementCell

abbrev mixed_seg_to_undef_seg (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_seg_to_undef_seg self.elementCell

abbrev seg_to_seg_shape (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.seg_to_seg_shape self.elementCell

abbrev seg_shape_to_seg (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.seg_shape_to_seg self.elementCell

abbrev full_shape_to_full (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.full_shape_to_full self.elementCell

abbrev undef_seg_to_undef_full (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.undef_seg_to_undef_full self.elementCell

abbrev seg_shape_to_full_shape (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.seg_shape_to_full_shape self.elementCell

abbrev missing_i_to_seg_head (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.missing_i_to_seg_head self.elementCell

abbrev mixed_missing_i_to_mixed_seg_head (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_missing_i_to_mixed_seg_head self.elementCell

abbrev undef_missing_i_to_undef_seg_head (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.undef_missing_i_to_undef_seg_head self.elementCell

abbrev missing_i_shape_to_seg_shape_head (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.missing_i_shape_to_seg_shape_head self.elementCell

abbrev missing_i_to_undef_missing_i (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.missing_i_to_undef_missing_i self.elementCell

abbrev mixed_missing_i_to_undef_missing_i (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_missing_i_to_undef_missing_i self.elementCell

abbrev undef_missing_i_to_mixed_missing_i (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.undef_missing_i_to_mixed_missing_i self.elementCell

abbrev missing_i_to_missing_i_shape (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.missing_i_to_missing_i_shape self.elementCell

abbrev full_to_undef_full (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.full_to_undef_full self.elementCell

abbrev mixed_seg_to_undef_full (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_seg_to_undef_full self.elementCell

abbrev mixed_full_to_undef_seg (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_full_to_undef_seg self.elementCell

abbrev mixed_full_to_undef_full (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_full_to_undef_full self.elementCell

abbrev full_to_full_shape (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.full_to_full_shape self.elementCell

abbrev missing_i_to_seg_tail (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.missing_i_to_seg_tail self.elementCell

abbrev mixed_missing_i_to_mixed_seg_tail (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_missing_i_to_mixed_seg_tail self.elementCell

abbrev undef_missing_i_to_undef_seg_tail (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.undef_missing_i_to_undef_seg_tail self.elementCell

abbrev missing_i_shape_to_seg_shape_tail (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.missing_i_shape_to_seg_shape_tail self.elementCell

abbrev seg_shape_to_undef_seg (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.seg_shape_to_undef_seg self.elementCell

abbrev full_shape_to_undef_full (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.full_shape_to_undef_full self.elementCell

abbrev undef_seg_to_align (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.undef_seg_to_align self.elementCell

abbrev seg_to_align (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.seg_to_align self.elementCell

abbrev mixed_seg_to_align (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_seg_to_align self.elementCell

abbrev seg_shape_to_align (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.seg_shape_to_align self.elementCell

abbrev full_to_align (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.full_to_align self.elementCell

abbrev mixed_full_to_align (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_full_to_align self.elementCell

abbrev undef_full_to_align (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.undef_full_to_align self.elementCell

abbrev full_shape_to_align (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.full_shape_to_align self.elementCell

abbrev undef_full_valid (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.undef_full_valid self.elementCell

abbrev full_shape_valid (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.full_shape_valid self.elementCell

abbrev seg_length_range (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.seg_length_range self.elementCell

abbrev mixed_seg_length_range (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_seg_length_range self.elementCell

abbrev undef_seg_length_range (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.undef_seg_length_range self.elementCell

abbrev seg_shape_length_range (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.seg_shape_length_range self.elementCell

abbrev full_length_range (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.full_length_range self.elementCell

abbrev mixed_full_length_range (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_full_length_range self.elementCell

abbrev undef_full_length_range (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.undef_full_length_range self.elementCell

abbrev full_shape_length_range (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.full_shape_length_range self.elementCell

abbrev mixed_at_to_undef_at (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_at_to_undef_at self.elementCell

abbrev mixed_at_shift (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_at_shift self.elementCell

abbrev seg_length (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.seg_length self.elementCell

abbrev seg_Zlength (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.seg_Zlength self.elementCell

abbrev seg_nil (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.seg_nil self.elementCell

abbrev seg_single (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.seg_single self.elementCell

abbrev mixed_seg_single (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_seg_single self.elementCell

abbrev undef_seg_single (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.undef_seg_single self.elementCell

abbrev seg_shape_single (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.seg_shape_single self.elementCell

abbrev full_length (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.full_length self.elementCell

abbrev full_Zlength (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.full_Zlength self.elementCell

abbrev mixed_seg_length (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_seg_length self.elementCell

abbrev mixed_seg_Zlength (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_seg_Zlength self.elementCell

abbrev mixed_seg_nil (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_seg_nil self.elementCell

abbrev mixed_full_length (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_full_length self.elementCell

abbrev mixed_full_Zlength (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_full_Zlength self.elementCell

abbrev mixed_missing_i_length (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_missing_i_length self.elementCell

abbrev mixed_missing_i_Zlength (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_missing_i_Zlength self.elementCell

abbrev missing_i_length (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.missing_i_length self.elementCell

abbrev missing_i_Zlength (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.missing_i_Zlength self.elementCell

abbrev seg_valid (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.seg_valid self.elementCell

abbrev mixed_seg_valid (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_seg_valid self.elementCell

abbrev undef_seg_valid (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.undef_seg_valid self.elementCell

abbrev seg_shape_valid (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.seg_shape_valid self.elementCell

abbrev seg_empty (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.seg_empty self.elementCell

abbrev mixed_seg_empty (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_seg_empty self.elementCell

abbrev undef_seg_empty (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.undef_seg_empty self.elementCell

abbrev seg_shape_empty (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.seg_shape_empty self.elementCell

abbrev seg_unfold (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.seg_unfold self.elementCell

abbrev mixed_seg_unfold (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_seg_unfold self.elementCell

abbrev undef_seg_unfold (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.undef_seg_unfold self.elementCell

abbrev seg_shape_unfold (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.seg_shape_unfold self.elementCell

abbrev missing_i_empty (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.missing_i_empty self.elementCell

abbrev mixed_missing_i_empty (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_missing_i_empty self.elementCell

abbrev undef_missing_i_empty (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.undef_missing_i_empty self.elementCell

abbrev missing_i_shape_empty (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.missing_i_shape_empty self.elementCell

abbrev missing_i_unfold (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.missing_i_unfold self.elementCell

abbrev mixed_missing_i_unfold (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_missing_i_unfold self.elementCell

abbrev undef_missing_i_unfold (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.undef_missing_i_unfold self.elementCell

abbrev missing_i_shape_unfold (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.missing_i_shape_unfold self.elementCell

abbrev full_empty (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.full_empty self.elementCell

abbrev mixed_full_empty (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_full_empty self.elementCell

abbrev undef_full_empty (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.undef_full_empty self.elementCell

abbrev full_shape_empty (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.full_shape_empty self.elementCell

-- Normalize the zero-index address inside the public facade, so clients see
-- a cell at x and can use their ordinary storage notation/property lemmas.
theorem full_unfold (self : ArrayFacade Arch Endian CRules DePredSig SLibSig)
    (x n : Int) (l : List self.A) (a : self.A) :
    CRules.logic_equiv (self.full x n (a :: l))
      (CRules.sepcon (self.cell x a) (self.seg x 1 n l)) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.full_unfold
    self.elementCell x n l a

abbrev mixed_full_unfold (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_full_unfold self.elementCell

abbrev undef_full_unfold (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.undef_full_unfold self.elementCell

abbrev full_shape_unfold (self : ArrayFacade Arch Endian CRules DePredSig SLibSig) :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.full_shape_unfold self.elementCell

end ArrayFacade


end ArrayLibSig

export ArrayLibSig
  (StoreBoolAsElement StoreCharAsElement StoreUCharAsElement StoreShortAsElement
    StoreUShortAsElement StoreIntAsElement StoreUIntAsElement
    StoreInt64AsElement StoreUInt64AsElement StoreInt128AsElement
    StoreUInt128AsElement StorePtrAsElement StoreFloatAsElement
    StoreDoubleAsElement StoreLongDoubleAsElement StoreFiniteFloatAsElement
    StoreFiniteDoubleAsElement StoreFiniteLongDoubleAsElement
    BoolArray CharArray UCharArray ShortArray UShortArray IntArray UIntArray
    Int64Array UInt64Array Int128Array UInt128Array PtrArray FloatArray
    DoubleArray LongDoubleArray FiniteFloatArray FiniteDoubleArray
    FiniteLongDoubleArray
    StoreBoolAsElement_sizeA_eq
    StoreCharAsElement_sizeA_eq
    StoreUCharAsElement_sizeA_eq
    StoreShortAsElement_sizeA_eq
    StoreUShortAsElement_sizeA_eq
    StoreIntAsElement_sizeA_eq
    StoreUIntAsElement_sizeA_eq
    StoreInt64AsElement_sizeA_eq
    StoreUInt64AsElement_sizeA_eq
    StoreInt128AsElement_sizeA_eq
    StoreUInt128AsElement_sizeA_eq
    StorePtrAsElement_sizeA_eq
    StoreFloatAsElement_sizeA_eq
    StoreDoubleAsElement_sizeA_eq
    StoreLongDoubleAsElement_sizeA_eq
    StoreFiniteFloatAsElement_sizeA_eq
    StoreFiniteDoubleAsElement_sizeA_eq
    StoreFiniteLongDoubleAsElement_sizeA_eq)

end SimpleC.SL.ArrayLib
