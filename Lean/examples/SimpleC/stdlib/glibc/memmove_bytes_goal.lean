import SimpleC.SL.LeanPrinterPrelude

import SimpleC.stdlib.glibc.memmove_lib
import SimpleC.stdlib.glibc.memmove_model

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.stdlib.glibc.memmove_bytes_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open scoped SimpleC SimpleC.SL.SAC CoqZ

local instance : SacContext := ⟨Snaive_C_Rules64⟩

local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch64⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.LittleEndian⟩

private noncomputable abbrev charArray := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray
private noncomputable abbrev charArray2 := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray2
private noncomputable abbrev charArray3 := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray3
private noncomputable abbrev charPtrArray2 := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharPtrArray2
private noncomputable abbrev ucharArray := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UCharArray
private noncomputable abbrev ucharArray2 := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UCharArray2
private noncomputable abbrev ucharArray3 := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UCharArray3
private noncomputable abbrev ucharPtrArray2 := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UCharPtrArray2
private noncomputable abbrev shortArray := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).ShortArray
private noncomputable abbrev shortArray2 := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).ShortArray2
private noncomputable abbrev shortArray3 := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).ShortArray3
private noncomputable abbrev shortPtrArray2 := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).ShortPtrArray2
private noncomputable abbrev ushortArray := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UShortArray
private noncomputable abbrev ushortArray2 := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UShortArray2
private noncomputable abbrev ushortArray3 := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UShortArray3
private noncomputable abbrev ushortPtrArray2 := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UShortPtrArray2
private noncomputable abbrev intArray := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).IntArray
private noncomputable abbrev intArray2 := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).IntArray2
private noncomputable abbrev intArray3 := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).IntArray3
private noncomputable abbrev intPtrArray2 := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).IntPtrArray2
private noncomputable abbrev uintArray := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UIntArray
private noncomputable abbrev uintArray2 := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UIntArray2
private noncomputable abbrev uintArray3 := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UIntArray3
private noncomputable abbrev uintPtrArray2 := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UIntPtrArray2
private noncomputable abbrev int64Array := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int64Array
private noncomputable abbrev int64Array2 := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int64Array2
private noncomputable abbrev int64Array3 := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int64Array3
private noncomputable abbrev int64PtrArray2 := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int64PtrArray2
private noncomputable abbrev uint64Array := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt64Array
private noncomputable abbrev uint64Array2 := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt64Array2
private noncomputable abbrev uint64Array3 := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt64Array3
private noncomputable abbrev uint64PtrArray2 := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt64PtrArray2
private noncomputable abbrev boolArray := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).BoolArray
private noncomputable abbrev boolArray2 := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).BoolArray2
private noncomputable abbrev boolArray3 := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).BoolArray3
private noncomputable abbrev int128Array := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int128Array
private noncomputable abbrev int128Array2 := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int128Array2
private noncomputable abbrev int128Array3 := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int128Array3
private noncomputable abbrev uint128Array := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt128Array
private noncomputable abbrev uint128Array2 := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt128Array2
private noncomputable abbrev uint128Array3 := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt128Array3
private noncomputable abbrev floatArray := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).FloatArray
private noncomputable abbrev floatArray2 := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).FloatArray2
private noncomputable abbrev floatArray3 := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).FloatArray3
private noncomputable abbrev doubleArray := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).DoubleArray
private noncomputable abbrev doubleArray2 := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).DoubleArray2
private noncomputable abbrev doubleArray3 := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).DoubleArray3
private noncomputable abbrev longDoubleArray := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).LongDoubleArray
private noncomputable abbrev longDoubleArray2 := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).LongDoubleArray2
private noncomputable abbrev longDoubleArray3 := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).LongDoubleArray3
private noncomputable abbrev ptrArray := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).PtrArray
private noncomputable abbrev ptrArray2 := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).PtrArray2
private noncomputable abbrev ptrArray3 := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).PtrArray3
private noncomputable abbrev ptrPtrArray2 := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).PtrPtrArray2
private noncomputable abbrev store_string := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).store_string

private noncomputable abbrev store_stringLit := ({ Snaive_C_Rules64 with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).store_stringLit

noncomputable def mm_load_byte_entail_wit_1 : Prop :=
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (p : Int) ,
forall (PreH1 : ((0 : Int) <= n1)) (PreH2 : ((0 : Int) <= n2)) (PreH3 : ( SimpleC.stdlib.glibc.memmove_lib.mm_in  p b1 n1 b2 n2)) (PreH4 : ( SimpleC.stdlib.glibc.memmove_lib.mm_initialized  m p)) ,
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)))
|--
  (EX v : Int,
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (m) (p)) = ((@Option.some Int) (v))) ” &&
  “ (b2 <= p) ” &&
  “ (p < (b2 + n2)) ” &&
  “ (((@Znth (Option Int)) ((p + ((-b2) * sizeof(UCHAR)))) (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m))) ((@Option.none Int))) = ((@Option.some Int) (v))) ”
  &&  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
  ** ((p) # UChar |-> (v))
  ** (ucharArray.mixed_missing_i p (0 : Int) (b2 - p) ((b2 + n2) - p) ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m))))
  ||
  (EX v : Int,
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (m) (p)) = ((@Option.some Int) (v))) ” &&
  “ (b1 <= p) ” &&
  “ (p < (b1 + n1)) ” &&
  “ (((@Znth (Option Int)) ((p + ((-b1) * sizeof(UCHAR)))) (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m))) ((@Option.none Int))) = ((@Option.some Int) (v))) ”
  &&  ((p) # UChar |-> (v))
  ** (ucharArray.mixed_missing_i p (0 : Int) (b1 - p) ((b1 + n1) - p) ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m))))

noncomputable def mm_load_byte_return_wit_1 : Prop :=
  (
forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (p : Int) (v : Int) ,
forall (PreH1 : (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (m) (p)) = ((@Option.some Int) (v)))) (PreH2 : (b1 <= p)) (PreH3 : (p < (b1 + n1))) (PreH4 : (((@Znth (Option Int)) ((p + ((-b1) * sizeof(UCHAR)))) (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m))) ((@Option.none Int))) = ((@Option.some Int) (v)))) ,
  ((p) # UChar |-> (v))
  ** (ucharArray.mixed_missing_i p (0 : Int) (b1 - p) ((b1 + n1) - p) ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)))
|--
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (m) (p)) = ((@Option.some Int) (v))) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 255) ”
  &&  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)))
) ∨
(
forall (b1 : Int) (n1 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (p : Int) (v : Int) ,
forall (PreH1 : (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (m) (p)) = ((@Option.some Int) (v)))) (PreH2 : (b1 <= p)) (PreH3 : (p < (b1 + n1))) (PreH4 : (((@Znth (Option Int)) ((p + ((-b1) * sizeof(UCHAR)))) (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m))) ((@Option.none Int))) = ((@Option.some Int) (v)))) ,
  ((p) # UChar |-> (v))
  ** (ucharArray.mixed_missing_i p (0 : Int) (b1 - p) ((b1 + n1) - p) ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
|--
  “ (v <= 255) ” &&
  “ ((0 : Int) <= v) ”
  &&  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
)

noncomputable def mm_load_byte_return_wit_1_split_goal_1 : Prop :=
  forall (b1 : Int) (n1 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (p : Int) (v : Int) ,
forall (PreH1 : (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (m) (p)) = ((@Option.some Int) (v)))) (PreH2 : (b1 <= p)) (PreH3 : (p < (b1 + n1))) (PreH4 : (((@Znth (Option Int)) ((p + ((-b1) * sizeof(UCHAR)))) (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m))) ((@Option.none Int))) = ((@Option.some Int) (v)))) ,
  ((p) # UChar |-> (v))
  ** (ucharArray.mixed_missing_i p (0 : Int) (b1 - p) ((b1 + n1) - p) ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
|--
  “ (v <= 255) ”

noncomputable def mm_load_byte_return_wit_1_split_goal_2 : Prop :=
  forall (b1 : Int) (n1 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (p : Int) (v : Int) ,
forall (PreH1 : (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (m) (p)) = ((@Option.some Int) (v)))) (PreH2 : (b1 <= p)) (PreH3 : (p < (b1 + n1))) (PreH4 : (((@Znth (Option Int)) ((p + ((-b1) * sizeof(UCHAR)))) (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m))) ((@Option.none Int))) = ((@Option.some Int) (v)))) ,
  ((p) # UChar |-> (v))
  ** (ucharArray.mixed_missing_i p (0 : Int) (b1 - p) ((b1 + n1) - p) ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
|--
  “ ((0 : Int) <= v) ”

noncomputable def mm_load_byte_return_wit_1_split_goal_spatial : Prop :=
  forall (b1 : Int) (n1 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (p : Int) (v : Int) ,
forall (PreH1 : (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (m) (p)) = ((@Option.some Int) (v)))) (PreH2 : (b1 <= p)) (PreH3 : (p < (b1 + n1))) (PreH4 : (((@Znth (Option Int)) ((p + ((-b1) * sizeof(UCHAR)))) (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m))) ((@Option.none Int))) = ((@Option.some Int) (v)))) ,
  ((p) # UChar |-> (v))
  ** (ucharArray.mixed_missing_i p (0 : Int) (b1 - p) ((b1 + n1) - p) ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
|--
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))

noncomputable def mm_load_byte_return_wit_2 : Prop :=
  (
forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (p : Int) (v : Int) ,
forall (PreH1 : (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (m) (p)) = ((@Option.some Int) (v)))) (PreH2 : (b2 <= p)) (PreH3 : (p < (b2 + n2))) (PreH4 : (((@Znth (Option Int)) ((p + ((-b2) * sizeof(UCHAR)))) (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m))) ((@Option.none Int))) = ((@Option.some Int) (v)))) ,
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
  ** ((p) # UChar |-> (v))
  ** (ucharArray.mixed_missing_i p (0 : Int) (b2 - p) ((b2 + n2) - p) ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)))
|--
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (m) (p)) = ((@Option.some Int) (v))) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 255) ”
  &&  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)))
) ∨
(
forall (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (p : Int) (v : Int) ,
forall (PreH1 : (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (m) (p)) = ((@Option.some Int) (v)))) (PreH2 : (b2 <= p)) (PreH3 : (p < (b2 + n2))) (PreH4 : (((@Znth (Option Int)) ((p + ((-b2) * sizeof(UCHAR)))) (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m))) ((@Option.none Int))) = ((@Option.some Int) (v)))) ,
  ((p) # UChar |-> (v))
  ** (ucharArray.mixed_missing_i p (0 : Int) (b2 - p) ((b2 + n2) - p) ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)))
|--
  “ (v <= 255) ” &&
  “ ((0 : Int) <= v) ”
  &&  (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)))
)

noncomputable def mm_load_byte_return_wit_2_split_goal_1 : Prop :=
  forall (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (p : Int) (v : Int) ,
forall (PreH1 : (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (m) (p)) = ((@Option.some Int) (v)))) (PreH2 : (b2 <= p)) (PreH3 : (p < (b2 + n2))) (PreH4 : (((@Znth (Option Int)) ((p + ((-b2) * sizeof(UCHAR)))) (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m))) ((@Option.none Int))) = ((@Option.some Int) (v)))) ,
  ((p) # UChar |-> (v))
  ** (ucharArray.mixed_missing_i p (0 : Int) (b2 - p) ((b2 + n2) - p) ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)))
|--
  “ (v <= 255) ”

noncomputable def mm_load_byte_return_wit_2_split_goal_2 : Prop :=
  forall (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (p : Int) (v : Int) ,
forall (PreH1 : (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (m) (p)) = ((@Option.some Int) (v)))) (PreH2 : (b2 <= p)) (PreH3 : (p < (b2 + n2))) (PreH4 : (((@Znth (Option Int)) ((p + ((-b2) * sizeof(UCHAR)))) (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m))) ((@Option.none Int))) = ((@Option.some Int) (v)))) ,
  ((p) # UChar |-> (v))
  ** (ucharArray.mixed_missing_i p (0 : Int) (b2 - p) ((b2 + n2) - p) ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)))
|--
  “ ((0 : Int) <= v) ”

noncomputable def mm_load_byte_return_wit_2_split_goal_spatial : Prop :=
  forall (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (p : Int) (v : Int) ,
forall (PreH1 : (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (m) (p)) = ((@Option.some Int) (v)))) (PreH2 : (b2 <= p)) (PreH3 : (p < (b2 + n2))) (PreH4 : (((@Znth (Option Int)) ((p + ((-b2) * sizeof(UCHAR)))) (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m))) ((@Option.none Int))) = ((@Option.some Int) (v)))) ,
  ((p) # UChar |-> (v))
  ** (ucharArray.mixed_missing_i p (0 : Int) (b2 - p) ((b2 + n2) - p) ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)))
|--
  (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)))

noncomputable def mm_store_byte_entail_wit_1 : Prop :=
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (p : Int) ,
forall (PreH1 : ((0 : Int) <= n1)) (PreH2 : ((0 : Int) <= n2)) (PreH3 : ( SimpleC.stdlib.glibc.memmove_lib.mm_in  p b1 n1 b2 n2)) (PreH4 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) ,
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)))
|--
  (“ ((0 : Int) <= n1) ” &&
  “ ((0 : Int) <= n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2) ” &&
  “ (b1 <= p) ” &&
  “ (p < (b1 + n1)) ”
  &&  ((p) # UChar |->_)
  ** (ucharArray.mixed_missing_i p (0 : Int) (b1 - p) ((b1 + n1) - p) ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m))))
  ||
  (“ ((0 : Int) <= n1) ” &&
  “ ((0 : Int) <= n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2) ” &&
  “ (b2 <= p) ” &&
  “ (p < (b2 + n2)) ”
  &&  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
  ** ((p) # UChar |->_)
  ** (ucharArray.mixed_missing_i p (0 : Int) (b2 - p) ((b2 + n2) - p) ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m))))

noncomputable def mm_store_byte_return_wit_1 : Prop :=
  (
forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (p : Int) (value : Int) ,
forall (PreH1 : ((0 : Int) <= n1)) (PreH2 : ((0 : Int) <= n2)) (PreH3 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH4 : (b1 <= p)) (PreH5 : (p < (b1 + n1))) ,
  ((p) # UChar |-> (value))
  ** (ucharArray.mixed_missing_i p (0 : Int) (b1 - p) ((b1 + n1) - p) ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)))
|--
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_write  (m) (p) (((@Option.some Int) (value)))))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_write  (m) (p) (((@Option.some Int) (value)))))))
) ∨
(
forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (p : Int) (value : Int) ,
forall (PreH1 : ((0 : Int) <= n1)) (PreH2 : ((0 : Int) <= n2)) (PreH3 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH4 : (b1 <= p)) (PreH5 : (p < (b1 + n1))) ,
  ((p) # UChar |-> (value))
  ** (ucharArray.mixed_missing_i p (0 : Int) (b1 - p) ((b1 + n1) - p) ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
|--
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_write  (m) (p) (((@Option.some Int) (value))))))) ”
  &&  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_write  (m) (p) (((@Option.some Int) (value)))))))
)

noncomputable def mm_store_byte_return_wit_1_split_goal_1 : Prop :=
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (p : Int) (value : Int) ,
forall (PreH1 : ((0 : Int) <= n1)) (PreH2 : ((0 : Int) <= n2)) (PreH3 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH4 : (b1 <= p)) (PreH5 : (p < (b1 + n1))) ,
  ((p) # UChar |-> (value))
  ** (ucharArray.mixed_missing_i p (0 : Int) (b1 - p) ((b1 + n1) - p) ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
|--
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_write  (m) (p) (((@Option.some Int) (value))))))) ”

noncomputable def mm_store_byte_return_wit_1_split_goal_spatial : Prop :=
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (p : Int) (value : Int) ,
forall (PreH1 : ((0 : Int) <= n1)) (PreH2 : ((0 : Int) <= n2)) (PreH3 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH4 : (b1 <= p)) (PreH5 : (p < (b1 + n1))) ,
  ((p) # UChar |-> (value))
  ** (ucharArray.mixed_missing_i p (0 : Int) (b1 - p) ((b1 + n1) - p) ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
|--
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_write  (m) (p) (((@Option.some Int) (value)))))))

noncomputable def mm_store_byte_return_wit_2 : Prop :=
  (
forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (p : Int) (value : Int) ,
forall (PreH1 : ((0 : Int) <= n1)) (PreH2 : ((0 : Int) <= n2)) (PreH3 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH4 : (b2 <= p)) (PreH5 : (p < (b2 + n2))) ,
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
  ** ((p) # UChar |-> (value))
  ** (ucharArray.mixed_missing_i p (0 : Int) (b2 - p) ((b2 + n2) - p) ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)))
|--
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_write  (m) (p) (((@Option.some Int) (value)))))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_write  (m) (p) (((@Option.some Int) (value)))))))
) ∨
(
forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (p : Int) (value : Int) ,
forall (PreH1 : ((0 : Int) <= n1)) (PreH2 : ((0 : Int) <= n2)) (PreH3 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH4 : (b2 <= p)) (PreH5 : (p < (b2 + n2))) ,
  ((p) # UChar |-> (value))
  ** (ucharArray.mixed_missing_i p (0 : Int) (b2 - p) ((b2 + n2) - p) ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)))
|--
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_write  (m) (p) (((@Option.some Int) (value))))))) ”
  &&  (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_write  (m) (p) (((@Option.some Int) (value)))))))
)

noncomputable def mm_store_byte_return_wit_2_split_goal_1 : Prop :=
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (p : Int) (value : Int) ,
forall (PreH1 : ((0 : Int) <= n1)) (PreH2 : ((0 : Int) <= n2)) (PreH3 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH4 : (b2 <= p)) (PreH5 : (p < (b2 + n2))) ,
  ((p) # UChar |-> (value))
  ** (ucharArray.mixed_missing_i p (0 : Int) (b2 - p) ((b2 + n2) - p) ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)))
|--
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_write  (m) (p) (((@Option.some Int) (value))))))) ”

noncomputable def mm_store_byte_return_wit_2_split_goal_spatial : Prop :=
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (p : Int) (value : Int) ,
forall (PreH1 : ((0 : Int) <= n1)) (PreH2 : ((0 : Int) <= n2)) (PreH3 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH4 : (b2 <= p)) (PreH5 : (p < (b2 + n2))) ,
  ((p) # UChar |-> (value))
  ** (ucharArray.mixed_missing_i p (0 : Int) (b2 - p) ((b2 + n2) - p) ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)))
|--
  (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_write  (m) (p) (((@Option.some Int) (value)))))))


structure VC_Correct : Type where
  proof_of_mm_load_byte_entail_wit_1 : mm_load_byte_entail_wit_1
  proof_of_mm_load_byte_return_wit_1 : mm_load_byte_return_wit_1
  proof_of_mm_load_byte_return_wit_2 : mm_load_byte_return_wit_2
  proof_of_mm_store_byte_entail_wit_1 : mm_store_byte_entail_wit_1
  proof_of_mm_store_byte_return_wit_1 : mm_store_byte_return_wit_1
  proof_of_mm_store_byte_return_wit_2 : mm_store_byte_return_wit_2

end SimpleC.stdlib.glibc.memmove_bytes_goal
