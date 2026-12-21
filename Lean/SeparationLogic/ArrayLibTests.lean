import SimpleC.SL.ArrayLib
import Lean.PrivateName
import Lean.Util.CollectAxioms

namespace ArrayLibTests

open SimpleC.SL.CArch
open SimpleC.SL.ArrayLib
open SimpleC.SL.ArrayLib.ArrayLibSig
open SimpleC.SL.ArrayLibCore.ArrayLibCoreSig
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.DerivedPredSigCompat
open SimpleC.SL.CNotation
open SimpleC.SL.StoreAux
open SimpleC.SL.StoreAux.StoreLibSig

open Lean Elab Command

private def resolveApiDecls (ids : Array Syntax) : CommandElabM (Array Name) :=
  ids.mapM fun id => liftCoreM <| realizeGlobalConstNoOverloadWithInfo id

private def apiTypeHash (names : Array Name) : CommandElabM UInt64 := do
  let env <- getEnv
  let mut result := hash names.size
  for name in names do
    let some info := env.find? name
      | throwError "ArrayLib facade API declaration '{name}' is missing"
    result := mixHash result (mixHash (hash name) (hash info.type))
  pure result

syntax (name := checkArrayLibFacadeContract)
  "#check_array_lib_facade_contract " "[" ident,* "]" " => " num : command

elab_rules : command
  | `(#check_array_lib_facade_contract [$ids:ident,*] => $expected:num) => do
      let names <- resolveApiDecls ids
      let some expected := expected.raw.isNatLit?
        | throwErrorAt expected "expected a natural-number API type hash"
      let actual <- apiTypeHash names
      unless actual = expected.toUInt64 do
        throwError "ArrayLib facade API type hash changed: expected {expected}, got {actual}"
      logInfo m!"ArrayLib facade API contract verified for {names.size} declarations"

-- Freeze the module counterpart, 18 element cells, 18 concrete arrays, the
-- elementCell projection, and every public ArrayFacade projection/method.
-- Includes the same explicit cell/undef_cell branches as core mixed_seg_unfold.
#check_array_lib_facade_contract [
  ArrayLibSig,
  ArrayLibSig.canonical,
  StoreBoolAsElement,
  StoreCharAsElement,
  StoreUCharAsElement,
  StoreShortAsElement,
  StoreUShortAsElement,
  StoreIntAsElement,
  StoreUIntAsElement,
  StoreInt64AsElement,
  StoreUInt64AsElement,
  StoreInt128AsElement,
  StoreUInt128AsElement,
  StorePtrAsElement,
  StoreFloatAsElement,
  StoreDoubleAsElement,
  StoreLongDoubleAsElement,
  StoreFiniteFloatAsElement,
  StoreFiniteDoubleAsElement,
  StoreFiniteLongDoubleAsElement,
  StoreBoolAsElement_sizeA_eq,
  StoreCharAsElement_sizeA_eq,
  StoreUCharAsElement_sizeA_eq,
  StoreShortAsElement_sizeA_eq,
  StoreUShortAsElement_sizeA_eq,
  StoreIntAsElement_sizeA_eq,
  StoreUIntAsElement_sizeA_eq,
  StoreInt64AsElement_sizeA_eq,
  StoreUInt64AsElement_sizeA_eq,
  StoreInt128AsElement_sizeA_eq,
  StoreUInt128AsElement_sizeA_eq,
  StorePtrAsElement_sizeA_eq,
  StoreFloatAsElement_sizeA_eq,
  StoreDoubleAsElement_sizeA_eq,
  StoreLongDoubleAsElement_sizeA_eq,
  StoreFiniteFloatAsElement_sizeA_eq,
  StoreFiniteDoubleAsElement_sizeA_eq,
  StoreFiniteLongDoubleAsElement_sizeA_eq,
  ArrayFacade,
  ArrayFacade.elementCell,
  BoolArray,
  CharArray,
  UCharArray,
  ShortArray,
  UShortArray,
  IntArray,
  UIntArray,
  Int64Array,
  UInt64Array,
  Int128Array,
  UInt128Array,
  PtrArray,
  ArrayLibSig.FloatArray,
  DoubleArray,
  LongDoubleArray,
  FiniteFloatArray,
  FiniteDoubleArray,
  FiniteLongDoubleArray,
  ArrayFacade.A,
  ArrayFacade.sizeA,
  ArrayFacade.cell,
  ArrayFacade.undef_cell,
  ArrayFacade.cell_to_undef,
  ArrayFacade.cell_to_align,
  ArrayFacade.undef_cell_to_align,
  ArrayFacade.index_addr,
  ArrayFacade.at_zero,
  ArrayFacade.undef_at_zero,
  ArrayFacade.at_shift,
  ArrayFacade.undef_at_shift,
  ArrayFacade.at_,
  ArrayFacade.undef_at,
  ArrayFacade.mixed_at,
  ArrayFacade.seg,
  ArrayFacade.missing_i,
  ArrayFacade.full,
  ArrayFacade.undef_seg,
  ArrayFacade.undef_missing_i,
  ArrayFacade.undef_full,
  ArrayFacade.seg_shape,
  ArrayFacade.missing_i_shape,
  ArrayFacade.full_shape,
  ArrayFacade.mixed_seg,
  ArrayFacade.mixed_missing_i,
  ArrayFacade.mixed_full,
  ArrayFacade.seg_split_to_missing_i,
  ArrayFacade.full_split_to_missing_i,
  ArrayFacade.mixed_seg_split_to_mixed_missing_i,
  ArrayFacade.mixed_full_split_to_mixed_missing_i,
  ArrayFacade.missing_i_merge_to_seg,
  ArrayFacade.missing_i_merge_to_full,
  ArrayFacade.mixed_missing_i_merge_to_mixed_seg,
  ArrayFacade.mixed_missing_i_merge_to_mixed_full,
  ArrayFacade.undef_seg_split_to_undef_missing_i,
  ArrayFacade.undef_full_split_to_undef_missing_i,
  ArrayFacade.undef_missing_i_merge_to_undef_seg,
  ArrayFacade.undef_missing_i_merge_to_undef_full,
  ArrayFacade.mixed_seg_split_to_undef_missing_i,
  ArrayFacade.mixed_full_split_to_undef_missing_i,
  ArrayFacade.mixed_missing_i_merge_to_undef_seg,
  ArrayFacade.mixed_missing_i_merge_to_undef_full,
  ArrayFacade.seg_shape_split_to_missing_i_shape,
  ArrayFacade.full_shape_split_to_missing_i_shape,
  ArrayFacade.missing_i_shape_merge_to_seg_shape,
  ArrayFacade.missing_i_shape_merge_to_full_shape,
  ArrayFacade.seg_split_to_seg,
  ArrayFacade.mixed_seg_split_to_mixed_seg,
  ArrayFacade.undef_seg_split_to_undef_seg,
  ArrayFacade.seg_shape_split_to_seg_shape,
  ArrayFacade.full_split_to_seg,
  ArrayFacade.mixed_full_split_to_mixed_seg,
  ArrayFacade.full_split_to_full,
  ArrayFacade.mixed_full_split_to_mixed_full,
  ArrayFacade.undef_full_split_to_undef_seg,
  ArrayFacade.undef_full_split_to_undef_full,
  ArrayFacade.full_shape_split_to_seg_shape,
  ArrayFacade.full_shape_split_to_full_shape,
  ArrayFacade.seg_merge_to_seg,
  ArrayFacade.mixed_seg_merge_to_mixed_seg,
  ArrayFacade.undef_seg_merge_to_undef_seg,
  ArrayFacade.seg_shape_merge_to_seg_shape,
  ArrayFacade.seg_merge_to_full,
  ArrayFacade.mixed_seg_merge_to_mixed_full,
  ArrayFacade.undef_seg_merge_to_undef_full,
  ArrayFacade.seg_shape_merge_to_full_shape,
  ArrayFacade.full_merge_to_full,
  ArrayFacade.mixed_full_merge_to_mixed_full,
  ArrayFacade.undef_full_merge_to_undef_full,
  ArrayFacade.full_shape_merge_to_full_shape,
  ArrayFacade.full_to_seg,
  ArrayFacade.undef_full_to_undef_seg,
  ArrayFacade.full_shape_to_seg_shape,
  ArrayFacade.mixed_full_to_mixed_seg,
  ArrayFacade.seg_to_mixed_seg,
  ArrayFacade.full_to_mixed_seg,
  ArrayFacade.mixed_seg_to_seg,
  ArrayFacade.missing_i_to_mixed_missing_i,
  ArrayFacade.mixed_missing_i_to_missing_i,
  ArrayFacade.undef_seg_to_mixed_seg,
  ArrayFacade.undef_full_to_mixed_seg,
  ArrayFacade.seg_shift,
  ArrayFacade.mixed_seg_shift,
  ArrayFacade.seg_0_shift,
  ArrayFacade.mixed_seg_0_shift,
  ArrayFacade.undef_seg_shift,
  ArrayFacade.undef_seg_0_shift,
  ArrayFacade.seg_shape_shift,
  ArrayFacade.seg_shape_0_shift,
  ArrayFacade.seg_to_full,
  ArrayFacade.mixed_seg_to_mixed_full,
  ArrayFacade.mixed_full_to_full,
  ArrayFacade.full_to_mixed_full,
  ArrayFacade.undef_full_to_mixed_full,
  ArrayFacade.seg_to_undef_seg,
  ArrayFacade.mixed_seg_to_undef_seg,
  ArrayFacade.seg_to_seg_shape,
  ArrayFacade.seg_shape_to_seg,
  ArrayFacade.full_shape_to_full,
  ArrayFacade.undef_seg_to_undef_full,
  ArrayFacade.seg_shape_to_full_shape,
  ArrayFacade.missing_i_to_seg_head,
  ArrayFacade.mixed_missing_i_to_mixed_seg_head,
  ArrayFacade.undef_missing_i_to_undef_seg_head,
  ArrayFacade.missing_i_shape_to_seg_shape_head,
  ArrayFacade.missing_i_to_undef_missing_i,
  ArrayFacade.mixed_missing_i_to_undef_missing_i,
  ArrayFacade.undef_missing_i_to_mixed_missing_i,
  ArrayFacade.missing_i_to_missing_i_shape,
  ArrayFacade.full_to_undef_full,
  ArrayFacade.mixed_seg_to_undef_full,
  ArrayFacade.mixed_full_to_undef_seg,
  ArrayFacade.mixed_full_to_undef_full,
  ArrayFacade.full_to_full_shape,
  ArrayFacade.missing_i_to_seg_tail,
  ArrayFacade.mixed_missing_i_to_mixed_seg_tail,
  ArrayFacade.undef_missing_i_to_undef_seg_tail,
  ArrayFacade.missing_i_shape_to_seg_shape_tail,
  ArrayFacade.seg_shape_to_undef_seg,
  ArrayFacade.full_shape_to_undef_full,
  ArrayFacade.undef_seg_to_align,
  ArrayFacade.seg_to_align,
  ArrayFacade.mixed_seg_to_align,
  ArrayFacade.seg_shape_to_align,
  ArrayFacade.full_to_align,
  ArrayFacade.mixed_full_to_align,
  ArrayFacade.undef_full_to_align,
  ArrayFacade.full_shape_to_align,
  ArrayFacade.undef_full_valid,
  ArrayFacade.full_shape_valid,
  ArrayFacade.seg_length_range,
  ArrayFacade.mixed_seg_length_range,
  ArrayFacade.undef_seg_length_range,
  ArrayFacade.seg_shape_length_range,
  ArrayFacade.full_length_range,
  ArrayFacade.mixed_full_length_range,
  ArrayFacade.undef_full_length_range,
  ArrayFacade.full_shape_length_range,
  ArrayFacade.mixed_at_to_undef_at,
  ArrayFacade.mixed_at_shift,
  ArrayFacade.seg_length,
  ArrayFacade.seg_Zlength,
  ArrayFacade.seg_nil,
  ArrayFacade.seg_single,
  ArrayFacade.mixed_seg_single,
  ArrayFacade.undef_seg_single,
  ArrayFacade.seg_shape_single,
  ArrayFacade.full_length,
  ArrayFacade.full_Zlength,
  ArrayFacade.mixed_seg_length,
  ArrayFacade.mixed_seg_Zlength,
  ArrayFacade.mixed_seg_nil,
  ArrayFacade.mixed_full_length,
  ArrayFacade.mixed_full_Zlength,
  ArrayFacade.mixed_missing_i_length,
  ArrayFacade.mixed_missing_i_Zlength,
  ArrayFacade.missing_i_length,
  ArrayFacade.missing_i_Zlength,
  ArrayFacade.seg_valid,
  ArrayFacade.mixed_seg_valid,
  ArrayFacade.undef_seg_valid,
  ArrayFacade.seg_shape_valid,
  ArrayFacade.seg_empty,
  ArrayFacade.mixed_seg_empty,
  ArrayFacade.undef_seg_empty,
  ArrayFacade.seg_shape_empty,
  ArrayFacade.seg_unfold,
  ArrayFacade.mixed_seg_unfold,
  ArrayFacade.undef_seg_unfold,
  ArrayFacade.seg_shape_unfold,
  ArrayFacade.missing_i_empty,
  ArrayFacade.mixed_missing_i_empty,
  ArrayFacade.undef_missing_i_empty,
  ArrayFacade.missing_i_shape_empty,
  ArrayFacade.missing_i_unfold,
  ArrayFacade.mixed_missing_i_unfold,
  ArrayFacade.undef_missing_i_unfold,
  ArrayFacade.missing_i_shape_unfold,
  ArrayFacade.full_empty,
  ArrayFacade.mixed_full_empty,
  ArrayFacade.undef_full_empty,
  ArrayFacade.full_shape_empty,
  ArrayFacade.full_unfold,
  ArrayFacade.mixed_full_unfold,
  ArrayFacade.undef_full_unfold,
  ArrayFacade.full_shape_unfold
] => 17506527127904002200

#check ArrayLibSig
#check ArrayLibSig.canonical
#check ArrayFacade
#check StoreBoolAsElement
#check StoreCharAsElement
#check StoreUCharAsElement
#check StoreShortAsElement
#check StoreUShortAsElement
#check StoreIntAsElement
#check StoreUIntAsElement
#check StoreInt64AsElement
#check StoreUInt64AsElement
#check StoreInt128AsElement
#check StoreUInt128AsElement
#check StoreFloatAsElement
#check StoreDoubleAsElement
#check StoreLongDoubleAsElement
#check StoreFiniteFloatAsElement
#check StoreFiniteDoubleAsElement
#check StoreFiniteLongDoubleAsElement
#check StorePtrAsElement
#check CharArray
#check UCharArray
#check ShortArray
#check UShortArray
#check IntArray
#check UIntArray
#check Int64Array
#check UInt64Array
#check Int128Array
#check UInt128Array
#check FloatArray
#check DoubleArray
#check LongDoubleArray
#check FiniteFloatArray
#check FiniteDoubleArray
#check FiniteLongDoubleArray
#check PtrArray

section

variable {CRules : SeparationLogicSig}
variable {DePredSig : DerivedPredSigCompat.Sig CRules}
variable {SLibSig : StoreLibSigCompat CRules DePredSig}

example : (StoreBoolAsElement Arch32 BigEndian CRules DePredSig SLibSig).A = Int := rfl
example : (StoreCharAsElement Arch32 BigEndian CRules DePredSig SLibSig).A = Int := rfl
example : (StoreUCharAsElement Arch32 BigEndian CRules DePredSig SLibSig).A = Int := rfl
example : (StoreShortAsElement Arch32 BigEndian CRules DePredSig SLibSig).A = Int := rfl
example : (StoreUShortAsElement Arch32 BigEndian CRules DePredSig SLibSig).A = Int := rfl
example : (StoreIntAsElement Arch32 BigEndian CRules DePredSig SLibSig).A = Int := rfl
example : (StoreUIntAsElement Arch32 BigEndian CRules DePredSig SLibSig).A = Int := rfl
example : (StoreInt64AsElement Arch32 BigEndian CRules DePredSig SLibSig).A = Int := rfl
example : (StoreUInt64AsElement Arch32 BigEndian CRules DePredSig SLibSig).A = Int := rfl
example : (StoreInt128AsElement Arch32 BigEndian CRules DePredSig SLibSig).A = Int := rfl
example : (StoreUInt128AsElement Arch32 BigEndian CRules DePredSig SLibSig).A = Int := rfl
example : (StoreFloatAsElement Arch32 BigEndian CRules DePredSig SLibSig).A =
    SimpleC.SL.FloatLib.fp32 := rfl
example : (StoreDoubleAsElement Arch32 BigEndian CRules DePredSig SLibSig).A =
    SimpleC.SL.FloatLib.fp64 := rfl
example : (StoreLongDoubleAsElement Arch32 BigEndian CRules DePredSig SLibSig).A =
    SimpleC.SL.FloatLib.fp128 := rfl
example : (StoreFiniteFloatAsElement Arch32 BigEndian CRules DePredSig SLibSig).A =
    SimpleC.SL.FloatLib.fp32 := rfl
example : (StoreFiniteDoubleAsElement Arch32 BigEndian CRules DePredSig SLibSig).A =
    SimpleC.SL.FloatLib.fp64 := rfl
example : (StoreFiniteLongDoubleAsElement Arch32 BigEndian CRules DePredSig SLibSig).A =
    SimpleC.SL.FloatLib.fp128 := rfl
example : (StorePtrAsElement Arch32 BigEndian CRules DePredSig SLibSig).A = Int := rfl

example (x lo a : Int) :
    (ArrayLib.at_ (StoreCharAsElement Arch32 BigEndian CRules DePredSig SLibSig)) x lo a =
      store_char CRules
        (x + lo * sizeof_front_end_type FET_char) a := rfl

example (x lo a : Int) :
    (ArrayLib.at_ (StorePtrAsElement Arch32 BigEndian CRules DePredSig SLibSig)) x lo a =
      store_ptr CRules (x + lo * 4) a := rfl

#check (CharArray Arch32 BigEndian CRules DePredSig SLibSig).full
#check (CharArray Arch32 BigEndian CRules DePredSig SLibSig).seg_split_to_seg
#check (UCharArray Arch32 BigEndian CRules DePredSig SLibSig).full
#check (ShortArray Arch32 BigEndian CRules DePredSig SLibSig).full
#check (UShortArray Arch32 BigEndian CRules DePredSig SLibSig).full
#check (IntArray Arch32 BigEndian CRules DePredSig SLibSig).full
#check (IntArray Arch32 BigEndian CRules DePredSig SLibSig).full_split_to_full
#check (IntArray Arch32 BigEndian CRules DePredSig SLibSig).full_merge_to_full
#check (IntArray Arch32 BigEndian CRules DePredSig SLibSig).full_length_range
#check (UIntArray Arch32 BigEndian CRules DePredSig SLibSig).full
#check (Int64Array Arch32 BigEndian CRules DePredSig SLibSig).full
#check (UInt64Array Arch32 BigEndian CRules DePredSig SLibSig).full
#check (Int128Array Arch32 BigEndian CRules DePredSig SLibSig).full
#check (UInt128Array Arch32 BigEndian CRules DePredSig SLibSig).full
#check (FloatArray Arch32 BigEndian CRules DePredSig SLibSig).full
#check (DoubleArray Arch32 BigEndian CRules DePredSig SLibSig).full
#check (LongDoubleArray Arch32 BigEndian CRules DePredSig SLibSig).full
#check (FiniteFloatArray Arch32 BigEndian CRules DePredSig SLibSig).full
#check (FiniteDoubleArray Arch32 BigEndian CRules DePredSig SLibSig).full
#check (FiniteLongDoubleArray Arch32 BigEndian CRules DePredSig SLibSig).full
#check (PtrArray Arch32 BigEndian CRules DePredSig SLibSig).full

example (x n : Int) (l : List Int) :
    CRules.derivable1
      ((IntArray Arch32 BigEndian CRules DePredSig SLibSig).full x n l)
      ((IntArray Arch32 BigEndian CRules DePredSig SLibSig).seg x 0 n l) :=
  (IntArray Arch32 BigEndian CRules DePredSig SLibSig).full_to_seg x n l

example (x n : Int) :
    CRules.logic_equiv
      ((IntArray Arch32 BigEndian CRules DePredSig SLibSig).full x n [])
      (CRules.andp (CRules.coq_prop (n = 0)) CRules.emp) := by
  ArraySimplify
  exact CRules.toContext.logic_equiv_refl _

example (x lo : Int) :
    CRules.logic_equiv
      ((PtrArray Arch32 BigEndian CRules DePredSig SLibSig).undef_seg x lo lo)
      CRules.emp := by
  ArraySimplify
  exact CRules.toContext.logic_equiv_refl _

example (n : Int) :
    CRules.logic_equiv
      (CRules.exp Int fun x =>
        (IntArray Arch32 BigEndian CRules DePredSig SLibSig).full x n [])
      (CRules.exp Int fun _ =>
        CRules.andp (CRules.coq_prop (n = 0)) CRules.emp) := by
  ArraySimplify
  exact CRules.toContext.logic_equiv_refl _

example (n : Int) :
    CRules.logic_equiv
      (CRules.exp Int fun x =>
        CRules.sepcon
          ((IntArray Arch32 BigEndian CRules DePredSig SLibSig).full x n [])
          ((IntArray Arch32 BigEndian CRules DePredSig SLibSig).full x n []))
      (CRules.exp Int fun _ =>
        CRules.sepcon
          (CRules.andp (CRules.coq_prop (n = 0)) CRules.emp)
          (CRules.andp (CRules.coq_prop (n = 0)) CRules.emp)) := by
  ArraySimplify
  exact CRules.toContext.logic_equiv_refl _

example (n : Int) :
    CRules.logic_equiv
      (CRules.allp Int fun x =>
        CRules.sepcon
          ((IntArray Arch32 BigEndian CRules DePredSig SLibSig).full x n [])
          ((IntArray Arch32 BigEndian CRules DePredSig SLibSig).full x n []))
      (CRules.allp Int fun _ =>
        CRules.sepcon
          (CRules.andp (CRules.coq_prop (n = 0)) CRules.emp)
          (CRules.andp (CRules.coq_prop (n = 0)) CRules.emp)) := by
  ArraySimplify
  exact CRules.toContext.logic_equiv_refl _

set_option maxHeartbeats 1000000 in
example (n : Int) (h : n >= 0) :
    CRules.logic_equiv
      (CRules.exp Int fun x =>
        CRules.sepcon
          ((PtrArray Arch32 BigEndian CRules DePredSig SLibSig).undef_full x (n + 1))
          ((PtrArray Arch32 BigEndian CRules DePredSig SLibSig).undef_full x (n + 1)))
      (CRules.exp Int fun x =>
        CRules.sepcon
          (CRules.sepcon
            ((PtrArray Arch32 BigEndian CRules DePredSig SLibSig).undef_cell x)
            ((PtrArray Arch32 BigEndian CRules DePredSig SLibSig).undef_seg x 1 (n + 1)))
          (CRules.sepcon
            ((PtrArray Arch32 BigEndian CRules DePredSig SLibSig).undef_cell x)
            ((PtrArray Arch32 BigEndian CRules DePredSig SLibSig).undef_seg x 1 (n + 1)))) := by
  ArraySimplify
  · exact CRules.toContext.logic_equiv_refl _
  · exact h
  · exact h

end

namespace CellContracts

open SimpleC.SL.FloatLib

variable {Arch : CArchSig} {Endian : CEndianSig} {R : SeparationLogicSig}
variable {D : DerivedPredSig Arch Endian R} {S : StoreLibSig Arch Endian R D}

-- The existing .A checks above cover all 18 payload types. These function
-- equalities additionally check exact-address arity and storage under arbitrary
-- architectures/endian choices, including finite-float versus ordinary stores.
-- Size checks deliberately invoke the public definition-derived lemmas.

theorem bool_cell :
    (StoreBoolAsElement Arch Endian R D S).cell =
      DerivedPredSig.store_bool Arch R := rfl

theorem bool_undef_cell :
    (StoreBoolAsElement Arch Endian R D S).undef_cell =
      DerivedPredSig.undef_store_bool Arch R := rfl

theorem bool_size :
    (StoreBoolAsElement Arch Endian R D S).sizeA = 1 :=
  StoreBoolAsElement_sizeA_eq Arch Endian R D S

theorem char_cell :
    (StoreCharAsElement Arch Endian R D S).cell =
      DerivedPredSig.store_char Arch Endian R := rfl

theorem char_undef_cell :
    (StoreCharAsElement Arch Endian R D S).undef_cell =
      DerivedPredSig.undef_store_char Arch R := rfl

theorem char_size :
    (StoreCharAsElement Arch Endian R D S).sizeA = 1 :=
  StoreCharAsElement_sizeA_eq Arch Endian R D S

theorem uchar_cell :
    (StoreUCharAsElement Arch Endian R D S).cell =
      DerivedPredSig.store_uchar Arch Endian R := rfl

theorem uchar_undef_cell :
    (StoreUCharAsElement Arch Endian R D S).undef_cell =
      DerivedPredSig.undef_store_uchar Arch R := rfl

theorem uchar_size :
    (StoreUCharAsElement Arch Endian R D S).sizeA = 1 :=
  StoreUCharAsElement_sizeA_eq Arch Endian R D S

theorem short_cell :
    (StoreShortAsElement Arch Endian R D S).cell =
      DerivedPredSig.store_short Arch Endian R := rfl

theorem short_undef_cell :
    (StoreShortAsElement Arch Endian R D S).undef_cell =
      DerivedPredSig.undef_store_short Arch R := rfl

theorem short_size :
    (StoreShortAsElement Arch Endian R D S).sizeA = 2 :=
  StoreShortAsElement_sizeA_eq Arch Endian R D S

theorem ushort_cell :
    (StoreUShortAsElement Arch Endian R D S).cell =
      DerivedPredSig.store_ushort Arch Endian R := rfl

theorem ushort_undef_cell :
    (StoreUShortAsElement Arch Endian R D S).undef_cell =
      DerivedPredSig.undef_store_ushort Arch R := rfl

theorem ushort_size :
    (StoreUShortAsElement Arch Endian R D S).sizeA = 2 :=
  StoreUShortAsElement_sizeA_eq Arch Endian R D S

theorem int_cell :
    (StoreIntAsElement Arch Endian R D S).cell =
      DerivedPredSig.store_int Arch Endian R := rfl

theorem int_undef_cell :
    (StoreIntAsElement Arch Endian R D S).undef_cell =
      DerivedPredSig.undef_store_int Arch R := rfl

theorem int_size :
    (StoreIntAsElement Arch Endian R D S).sizeA = 4 :=
  StoreIntAsElement_sizeA_eq Arch Endian R D S

theorem uint_cell :
    (StoreUIntAsElement Arch Endian R D S).cell =
      DerivedPredSig.store_uint Arch Endian R := rfl

theorem uint_undef_cell :
    (StoreUIntAsElement Arch Endian R D S).undef_cell =
      DerivedPredSig.undef_store_uint Arch R := rfl

theorem uint_size :
    (StoreUIntAsElement Arch Endian R D S).sizeA = 4 :=
  StoreUIntAsElement_sizeA_eq Arch Endian R D S

theorem int64_cell :
    (StoreInt64AsElement Arch Endian R D S).cell =
      DerivedPredSig.store_int64 Arch Endian R := rfl

theorem int64_undef_cell :
    (StoreInt64AsElement Arch Endian R D S).undef_cell =
      DerivedPredSig.undef_store_int64 Arch R := rfl

theorem int64_size :
    (StoreInt64AsElement Arch Endian R D S).sizeA = 8 :=
  StoreInt64AsElement_sizeA_eq Arch Endian R D S

theorem uint64_cell :
    (StoreUInt64AsElement Arch Endian R D S).cell =
      DerivedPredSig.store_uint64 Arch Endian R := rfl

theorem uint64_undef_cell :
    (StoreUInt64AsElement Arch Endian R D S).undef_cell =
      DerivedPredSig.undef_store_uint64 Arch R := rfl

theorem uint64_size :
    (StoreUInt64AsElement Arch Endian R D S).sizeA = 8 :=
  StoreUInt64AsElement_sizeA_eq Arch Endian R D S

theorem int128_cell :
    (StoreInt128AsElement Arch Endian R D S).cell =
      DerivedPredSig.store_int128 Arch Endian R := rfl

theorem int128_undef_cell :
    (StoreInt128AsElement Arch Endian R D S).undef_cell =
      DerivedPredSig.undef_store_int128 Arch R := rfl

theorem int128_size :
    (StoreInt128AsElement Arch Endian R D S).sizeA = 16 :=
  StoreInt128AsElement_sizeA_eq Arch Endian R D S

theorem uint128_cell :
    (StoreUInt128AsElement Arch Endian R D S).cell =
      DerivedPredSig.store_uint128 Arch Endian R := rfl

theorem uint128_undef_cell :
    (StoreUInt128AsElement Arch Endian R D S).undef_cell =
      DerivedPredSig.undef_store_uint128 Arch R := rfl

theorem uint128_size :
    (StoreUInt128AsElement Arch Endian R D S).sizeA = 16 :=
  StoreUInt128AsElement_sizeA_eq Arch Endian R D S

theorem ptr_cell :
    (StorePtrAsElement Arch Endian R D S).cell =
      DerivedPredSig.store_ptr Arch Endian R := rfl

theorem ptr_undef_cell :
    (StorePtrAsElement Arch Endian R D S).undef_cell =
      DerivedPredSig.undef_store_ptr Arch R := rfl

theorem ptr_size :
    (StorePtrAsElement Arch Endian R D S).sizeA = Arch.ptr_size_Z :=
  StorePtrAsElement_sizeA_eq Arch Endian R D S

theorem float_cell :
    (StoreFloatAsElement Arch Endian R D S).cell =
      DerivedPredSig.store_float Arch Endian R := rfl

theorem float_undef_cell :
    (StoreFloatAsElement Arch Endian R D S).undef_cell =
      DerivedPredSig.undef_store_float Arch R := rfl

theorem float_size :
    (StoreFloatAsElement Arch Endian R D S).sizeA = 4 :=
  StoreFloatAsElement_sizeA_eq Arch Endian R D S

theorem double_cell :
    (StoreDoubleAsElement Arch Endian R D S).cell =
      DerivedPredSig.store_double Arch Endian R := rfl

theorem double_undef_cell :
    (StoreDoubleAsElement Arch Endian R D S).undef_cell =
      DerivedPredSig.undef_store_double Arch R := rfl

theorem double_size :
    (StoreDoubleAsElement Arch Endian R D S).sizeA = 8 :=
  StoreDoubleAsElement_sizeA_eq Arch Endian R D S

theorem long_double_cell :
    (StoreLongDoubleAsElement Arch Endian R D S).cell =
      DerivedPredSig.store_long_double Arch Endian R := rfl

theorem long_double_undef_cell :
    (StoreLongDoubleAsElement Arch Endian R D S).undef_cell =
      DerivedPredSig.undef_store_long_double Arch R := rfl

theorem long_double_size :
    (StoreLongDoubleAsElement Arch Endian R D S).sizeA = 16 :=
  StoreLongDoubleAsElement_sizeA_eq Arch Endian R D S

theorem finite_float_cell :
    (StoreFiniteFloatAsElement Arch Endian R D S).cell =
      DerivedPredSig.store_finite_float Arch Endian R := rfl

theorem finite_float_undef_cell :
    (StoreFiniteFloatAsElement Arch Endian R D S).undef_cell =
      DerivedPredSig.undef_store_finite_float Arch R := rfl

theorem finite_float_size :
    (StoreFiniteFloatAsElement Arch Endian R D S).sizeA = 4 :=
  StoreFiniteFloatAsElement_sizeA_eq Arch Endian R D S

theorem finite_double_cell :
    (StoreFiniteDoubleAsElement Arch Endian R D S).cell =
      DerivedPredSig.store_finite_double Arch Endian R := rfl

theorem finite_double_undef_cell :
    (StoreFiniteDoubleAsElement Arch Endian R D S).undef_cell =
      DerivedPredSig.undef_store_finite_double Arch R := rfl

theorem finite_double_size :
    (StoreFiniteDoubleAsElement Arch Endian R D S).sizeA = 8 :=
  StoreFiniteDoubleAsElement_sizeA_eq Arch Endian R D S

theorem finite_long_double_cell :
    (StoreFiniteLongDoubleAsElement Arch Endian R D S).cell =
      DerivedPredSig.store_finite_long_double Arch Endian R := rfl

theorem finite_long_double_undef_cell :
    (StoreFiniteLongDoubleAsElement Arch Endian R D S).undef_cell =
      DerivedPredSig.undef_store_finite_long_double Arch R := rfl

theorem finite_long_double_size :
    (StoreFiniteLongDoubleAsElement Arch Endian R D S).sizeA = 16 :=
  StoreFiniteLongDoubleAsElement_sizeA_eq Arch Endian R D S

-- Bool permits the integer encodings 0 and 1, not arbitrary byte values.
-- The positive cases assume only the actual address and byte ownership.
theorem bool_zero (p : Int) :
    R.derivable1
      (R.andp (R.coq_prop (DerivedPredSig.isvalidptr_char Arch p))
        (DerivedPredSig.store_byte R p 0))
      ((StoreBoolAsElement Arch Endian R D S).cell p (0 : Int)) := by
  intro _ h
  exact ⟨⟨⟨⟨h.1.1, by omega, by simpa using h.1.2⟩,
    by simp [CArchSig.aligned, Z.modulo]⟩, Or.inl rfl⟩, h.2⟩

theorem bool_one (p : Int) :
    R.derivable1
      (R.andp (R.coq_prop (DerivedPredSig.isvalidptr_char Arch p))
        (DerivedPredSig.store_byte R p 1))
      ((StoreBoolAsElement Arch Endian R D S).cell p (1 : Int)) := by
  intro _ h
  exact ⟨⟨⟨⟨h.1.1, by omega, by simpa using h.1.2⟩,
    by simp [CArchSig.aligned, Z.modulo]⟩, Or.inr rfl⟩, h.2⟩

theorem bool_range (p v : Int) :
    R.derivable1 ((StoreBoolAsElement Arch Endian R D S).cell p v)
      (R.coq_prop (0 ≤ v ∧ v ≤ 1)) :=
  valid_store_bool (Arch := Arch) R p v

theorem bool_reject_two (p : Int) :
    R.derivable1 ((StoreBoolAsElement Arch Endian R D S).cell p (2 : Int))
      (R.coq_prop False) := by
  intro state h
  have hrange := valid_store_bool (Arch := Arch) R p 2 state h
  have hbad : (2 : Int) ≤ 1 := hrange.2
  omega

end CellContracts

section NotationContracts

set_option autoImplicit false

open AUXLib
open scoped SimpleC.SL.SAC

variable [ctx : SacContext]

-- The notation is driven by an actual context parameter. A polymorphic local
-- instance built from an unconstrained R cannot infer that R from SacContext.
private abbrev R : SeparationLogicSig := ctx.CRules

variable {D : DerivedPredSigCompat.Sig R} {S : StoreLibSigCompat R D}

theorem intCellNotation (p v : Int) :
    (StoreIntAsElement Arch32 BigEndian R D S).cell p v = (p # INT |-> v) := rfl

theorem ptrCellNotation (p v : Int) :
    (StorePtrAsElement Arch32 BigEndian R D S).cell p v = (p # PTR |-> v) := rfl

theorem boolCellNotation (p v : Int) :
    (StoreBoolAsElement Arch32 BigEndian R D S).cell p v = (p # BOOL |-> v) := rfl

theorem boolUndefCellNotation (p : Int) :
    (StoreBoolAsElement Arch32 BigEndian R D S).undef_cell p = (p # BOOL |->_) := rfl

theorem intMergeNotation (p i n v : Int) (l : List Int) (h : 0 ≤ i ∧ i < n) :
    ((p + i * 4) # INT |-> v) **
        (IntArray Arch32 BigEndian R D S).missing_i p i 0 n l |--
      (IntArray Arch32 BigEndian R D S).full p n (replace_Znth i v l) := by
  sep_apply ((IntArray Arch32 BigEndian R D S).missing_i_merge_to_full p i n v l h)
  cancel

theorem ptrMergeNotation (p i n v : Int) (l : List Int) (h : 0 ≤ i ∧ i < n) :
    ((p + i * 4) # PTR |-> v) **
        (PtrArray Arch32 BigEndian R D S).missing_i p i 0 n l |--
      (PtrArray Arch32 BigEndian R D S).full p n (replace_Znth i v l) := by
  sep_apply ((PtrArray Arch32 BigEndian R D S).missing_i_merge_to_full p i n v l h)
  cancel

theorem boolMergeNotation (p i n v : Int) (l : List Int) (h : 0 ≤ i ∧ i < n) :
    ((p + i * 1) # BOOL |-> v) **
        (BoolArray Arch32 BigEndian R D S).missing_i p i 0 n l |--
      (BoolArray Arch32 BigEndian R D S).full p n (replace_Znth i v l) := by
  sep_apply ((BoolArray Arch32 BigEndian R D S).missing_i_merge_to_full p i n v l h)
  cancel

end NotationContracts

#print axioms SimpleC.SL.ArrayLib.ArrayLibSig.StoreCharAsElement
#print axioms SimpleC.SL.ArrayLib.ArrayLibSig.StoreIntAsElement
#print axioms SimpleC.SL.ArrayLib.ArrayLibSig.StoreFloatAsElement
#print axioms SimpleC.SL.ArrayLib.ArrayLibSig.StoreFiniteLongDoubleAsElement
#print axioms SimpleC.SL.ArrayLib.ArrayLibSig.StorePtrAsElement

end ArrayLibTests

open Lean Elab Command in
run_cmd do
  let roots := #[`SimpleC.SL.ArrayLib, `ArrayLibTests]
  let env ← getEnv
  let mut count := 0
  for root in roots do
    unless env.constants.toList.any (fun (name, _) =>
        root.isPrefixOf (privateToUserName name)) do
      throwError "element-cell audit is missing namespace {root}"
  for (name, info) in env.constants.toList do
    if roots.any (fun root => root.isPrefixOf (privateToUserName name)) then
      count := count + 1
      match info with
      | .axiomInfo _ => throwError "element-cell source/test axiom: {name}"
      | _ => pure ()
      for ax in (← collectAxioms name) do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on unexpected axiom {ax}"
  logInfo m!"Element-cell proof audit: {count} declarations without source axioms or sorryAx"
