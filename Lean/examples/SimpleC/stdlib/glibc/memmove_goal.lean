import SimpleC.SL.LeanPrinterPrelude

import SimpleC.stdlib.glibc.memmove_contract_lib
import SimpleC.stdlib.glibc.memmove_lib
import SimpleC.stdlib.glibc.memmove_model

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.stdlib.glibc.memmove_goal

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

noncomputable def memmove_safety_wit_1 : Prop :=
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : ((0 : Int) <= n1)) (PreH3 : ((0 : Int) <= n2)) (PreH4 : (n = (0 : Int))) (PreH5 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH6 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def memmove_safety_wit_2 : Prop :=
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : ((0 : Int) <= n1)) (PreH3 : ((0 : Int) <= n2)) (PreH4 : ((0 : Int) <= src)) (PreH5 : ((src + (n * sizeof(PTR))) <= 18446744073709551615)) (PreH6 : ((0 : Int) <= dest)) (PreH7 : ((dest + (n * sizeof(PTR))) <= 18446744073709551615)) (PreH8 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH9 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def memmove_safety_wit_3 : Prop :=
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : (n ≠ (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : ((0 : Int) <= n1)) (PreH4 : ((0 : Int) <= n2)) (PreH5 : (n = (0 : Int))) (PreH6 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH7 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)))
|--
  “ False ”

noncomputable def memmove_return_wit_1 : Prop :=
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((dest - src)) (64)) >= n)) (PreH2 : (n ≠ (0 : Int))) (PreH3 : ((0 : Int) <= n)) (PreH4 : ((0 : Int) <= n1)) (PreH5 : ((0 : Int) <= n2)) (PreH6 : ((0 : Int) <= src)) (PreH7 : ((src + (n * sizeof(PTR))) <= 18446744073709551615)) (PreH8 : ((0 : Int) <= dest)) (PreH9 : ((dest + (n * sizeof(PTR))) <= 18446744073709551615)) (PreH10 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH11 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n)))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n)))))
|--
  “ (dest = dest) ”
  &&  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n)))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n)))))

noncomputable def memmove_return_wit_2 : Prop :=
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((dest - src)) (64)) < n)) (PreH2 : (n ≠ (0 : Int))) (PreH3 : ((0 : Int) <= n)) (PreH4 : ((0 : Int) <= n1)) (PreH5 : ((0 : Int) <= n2)) (PreH6 : ((0 : Int) <= src)) (PreH7 : ((src + (n * sizeof(PTR))) <= 18446744073709551615)) (PreH8 : ((0 : Int) <= dest)) (PreH9 : ((dest + (n * sizeof(PTR))) <= 18446744073709551615)) (PreH10 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH11 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n)))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n)))))
|--
  “ (dest = dest) ”
  &&  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n)))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n)))))

noncomputable def memmove_return_wit_3 : Prop :=
  (
forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : (n = (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : ((0 : Int) <= n1)) (PreH4 : ((0 : Int) <= n2)) (PreH5 : (n = (0 : Int))) (PreH6 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH7 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)))
|--
  “ (dest = dest) ”
  &&  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n)))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n)))))
) ∨
(
forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : (n = (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : ((0 : Int) <= n1)) (PreH4 : ((0 : Int) <= n2)) (PreH5 : (n = (0 : Int))) (PreH6 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH7 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  TT && emp 
|--
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((0 : Int)))))) ” &&
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((0 : Int)))))) ”
  &&  emp
)

noncomputable def memmove_return_wit_3_split_goal_1 : Prop :=
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : (n = (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : ((0 : Int) <= n1)) (PreH4 : ((0 : Int) <= n2)) (PreH5 : (n = (0 : Int))) (PreH6 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH7 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((0 : Int))))))

noncomputable def memmove_return_wit_3_split_goal_2 : Prop :=
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : (n = (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : ((0 : Int) <= n1)) (PreH4 : ((0 : Int) <= n2)) (PreH5 : (n = (0 : Int))) (PreH6 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH7 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((0 : Int))))))

noncomputable def memmove_return_wit_4 : Prop :=
  (
forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : (n = (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : ((0 : Int) <= n1)) (PreH4 : ((0 : Int) <= n2)) (PreH5 : ((0 : Int) <= src)) (PreH6 : ((src + (n * sizeof(PTR))) <= 18446744073709551615)) (PreH7 : ((0 : Int) <= dest)) (PreH8 : ((dest + (n * sizeof(PTR))) <= 18446744073709551615)) (PreH9 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH10 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)))
|--
  “ (dest = dest) ”
  &&  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n)))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n)))))
) ∨
(
forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : (n = (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : ((0 : Int) <= n1)) (PreH4 : ((0 : Int) <= n2)) (PreH5 : ((0 : Int) <= src)) (PreH6 : ((src + (n * sizeof(PTR))) <= 18446744073709551615)) (PreH7 : ((0 : Int) <= dest)) (PreH8 : ((dest + (n * sizeof(PTR))) <= 18446744073709551615)) (PreH9 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH10 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  TT && emp 
|--
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((0 : Int)))))) ” &&
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((0 : Int)))))) ”
  &&  emp
)

noncomputable def memmove_return_wit_4_split_goal_1 : Prop :=
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : (n = (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : ((0 : Int) <= n1)) (PreH4 : ((0 : Int) <= n2)) (PreH5 : ((0 : Int) <= src)) (PreH6 : ((src + (n * sizeof(PTR))) <= 18446744073709551615)) (PreH7 : ((0 : Int) <= dest)) (PreH8 : ((dest + (n * sizeof(PTR))) <= 18446744073709551615)) (PreH9 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH10 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((0 : Int))))))

noncomputable def memmove_return_wit_4_split_goal_2 : Prop :=
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : (n = (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : ((0 : Int) <= n1)) (PreH4 : ((0 : Int) <= n2)) (PreH5 : ((0 : Int) <= src)) (PreH6 : ((src + (n * sizeof(PTR))) <= 18446744073709551615)) (PreH7 : ((0 : Int) <= dest)) (PreH8 : ((dest + (n * sizeof(PTR))) <= 18446744073709551615)) (PreH9 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH10 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((0 : Int))))))

noncomputable def memmove_partial_solve_wit_1_pure : Prop :=
  (
forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((dest - src)) (64)) >= n)) (PreH2 : (n ≠ (0 : Int))) (PreH3 : ((0 : Int) <= n)) (PreH4 : ((0 : Int) <= n1)) (PreH5 : ((0 : Int) <= n2)) (PreH6 : ((0 : Int) <= src)) (PreH7 : ((src + (n * sizeof(PTR))) <= 18446744073709551615)) (PreH8 : ((0 : Int) <= dest)) (PreH9 : ((dest + (n * sizeof(PTR))) <= 18446744073709551615)) (PreH10 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH11 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  ((( &( "srcp" ) )) # UInt64 |-> (src))
  ** ((( &( "dstp" ) )) # UInt64 |-> (dest))
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)))
|--
  “ ( SimpleC.stdlib.glibc.memmove_contract_lib.mm_forward_ok  src dest n) ”
) ∨
(
forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : (n <= 18446744073709551615)) (PreH2 : (dest <= 18446744073709551615)) (PreH3 : (src <= 18446744073709551615)) (PreH4 : (n >= (0 : Int))) (PreH5 : (dest >= (0 : Int))) (PreH6 : (src >= (0 : Int))) (PreH7 : ((unsigned_last_nbits ((dest - src)) (64)) >= n)) (PreH8 : (n ≠ (0 : Int))) (PreH9 : ((0 : Int) <= n)) (PreH10 : ((0 : Int) <= n1)) (PreH11 : ((0 : Int) <= n2)) (PreH12 : ((0 : Int) <= src)) (PreH13 : ((src + (n * sizeof(PTR))) <= 18446744073709551615)) (PreH14 : ((0 : Int) <= dest)) (PreH15 : ((dest + (n * sizeof(PTR))) <= 18446744073709551615)) (PreH16 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH17 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  ((( &( "srcp" ) )) # UInt64 |-> (src))
  ** ((( &( "dstp" ) )) # UInt64 |-> (dest))
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)))
|--
  “ ( SimpleC.stdlib.glibc.memmove_contract_lib.mm_forward_ok  src dest n) ”
)

noncomputable def memmove_partial_solve_wit_1_pure_split_goal_1 : Prop :=
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : (n <= 18446744073709551615)) (PreH2 : (dest <= 18446744073709551615)) (PreH3 : (src <= 18446744073709551615)) (PreH4 : (n >= (0 : Int))) (PreH5 : (dest >= (0 : Int))) (PreH6 : (src >= (0 : Int))) (PreH7 : ((unsigned_last_nbits ((dest - src)) (64)) >= n)) (PreH8 : (n ≠ (0 : Int))) (PreH9 : ((0 : Int) <= n)) (PreH10 : ((0 : Int) <= n1)) (PreH11 : ((0 : Int) <= n2)) (PreH12 : ((0 : Int) <= src)) (PreH13 : ((src + (n * sizeof(PTR))) <= 18446744073709551615)) (PreH14 : ((0 : Int) <= dest)) (PreH15 : ((dest + (n * sizeof(PTR))) <= 18446744073709551615)) (PreH16 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH17 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  ((( &( "srcp" ) )) # UInt64 |-> (src))
  ** ((( &( "dstp" ) )) # UInt64 |-> (dest))
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)))
|--
  “ ( SimpleC.stdlib.glibc.memmove_contract_lib.mm_forward_ok  src dest n) ”

noncomputable def memmove_partial_solve_wit_1_aux : Prop :=
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((dest - src)) (64)) >= n)) (PreH2 : (n ≠ (0 : Int))) (PreH3 : ((0 : Int) <= n)) (PreH4 : ((0 : Int) <= n1)) (PreH5 : ((0 : Int) <= n2)) (PreH6 : ((0 : Int) <= src)) (PreH7 : ((src + (n * sizeof(PTR))) <= 18446744073709551615)) (PreH8 : ((0 : Int) <= dest)) (PreH9 : ((dest + (n * sizeof(PTR))) <= 18446744073709551615)) (PreH10 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH11 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)))
|--
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= n1) ” &&
  “ ((0 : Int) <= n2) ” &&
  “ ((0 : Int) <= src) ” &&
  “ ((src + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ((0 : Int) <= dest) ” &&
  “ ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_contract_lib.mm_forward_ok  src dest n) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2) ” &&
  “ ((unsigned_last_nbits ((dest - src)) (64)) >= n) ” &&
  “ (n ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= n1) ” &&
  “ ((0 : Int) <= n2) ” &&
  “ ((0 : Int) <= src) ” &&
  “ ((src + (n * sizeof(PTR))) <= 18446744073709551615) ” &&
  “ ((0 : Int) <= dest) ” &&
  “ ((dest + (n * sizeof(PTR))) <= 18446744073709551615) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2) ”
  &&  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)))

noncomputable def memmove_partial_solve_wit_1 : Prop := memmove_partial_solve_wit_1_pure -> memmove_partial_solve_wit_1_aux

noncomputable def memmove_partial_solve_wit_2_pure : Prop :=
  (
forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((dest - src)) (64)) < n)) (PreH2 : (n ≠ (0 : Int))) (PreH3 : ((0 : Int) <= n)) (PreH4 : ((0 : Int) <= n1)) (PreH5 : ((0 : Int) <= n2)) (PreH6 : ((0 : Int) <= src)) (PreH7 : ((src + (n * sizeof(PTR))) <= 18446744073709551615)) (PreH8 : ((0 : Int) <= dest)) (PreH9 : ((dest + (n * sizeof(PTR))) <= 18446744073709551615)) (PreH10 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH11 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  ((( &( "srcp" ) )) # UInt64 |-> (src))
  ** ((( &( "dstp" ) )) # UInt64 |-> (dest))
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)))
|--
  “ (src <= dest) ”
) ∨
(
forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : (n <= 18446744073709551615)) (PreH2 : (dest <= 18446744073709551615)) (PreH3 : (src <= 18446744073709551615)) (PreH4 : (n >= (0 : Int))) (PreH5 : (dest >= (0 : Int))) (PreH6 : (src >= (0 : Int))) (PreH7 : ((unsigned_last_nbits ((dest - src)) (64)) < n)) (PreH8 : (n ≠ (0 : Int))) (PreH9 : ((0 : Int) <= n)) (PreH10 : ((0 : Int) <= n1)) (PreH11 : ((0 : Int) <= n2)) (PreH12 : ((0 : Int) <= src)) (PreH13 : ((src + (n * sizeof(PTR))) <= 18446744073709551615)) (PreH14 : ((0 : Int) <= dest)) (PreH15 : ((dest + (n * sizeof(PTR))) <= 18446744073709551615)) (PreH16 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH17 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  ((( &( "srcp" ) )) # UInt64 |-> (src))
  ** ((( &( "dstp" ) )) # UInt64 |-> (dest))
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)))
|--
  “ (src <= dest) ”
)

noncomputable def memmove_partial_solve_wit_2_pure_split_goal_1 : Prop :=
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : (n <= 18446744073709551615)) (PreH2 : (dest <= 18446744073709551615)) (PreH3 : (src <= 18446744073709551615)) (PreH4 : (n >= (0 : Int))) (PreH5 : (dest >= (0 : Int))) (PreH6 : (src >= (0 : Int))) (PreH7 : ((unsigned_last_nbits ((dest - src)) (64)) < n)) (PreH8 : (n ≠ (0 : Int))) (PreH9 : ((0 : Int) <= n)) (PreH10 : ((0 : Int) <= n1)) (PreH11 : ((0 : Int) <= n2)) (PreH12 : ((0 : Int) <= src)) (PreH13 : ((src + (n * sizeof(PTR))) <= 18446744073709551615)) (PreH14 : ((0 : Int) <= dest)) (PreH15 : ((dest + (n * sizeof(PTR))) <= 18446744073709551615)) (PreH16 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH17 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  ((( &( "srcp" ) )) # UInt64 |-> (src))
  ** ((( &( "dstp" ) )) # UInt64 |-> (dest))
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)))
|--
  “ (src <= dest) ”

noncomputable def memmove_partial_solve_wit_2_aux : Prop :=
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((dest - src)) (64)) < n)) (PreH2 : (n ≠ (0 : Int))) (PreH3 : ((0 : Int) <= n)) (PreH4 : ((0 : Int) <= n1)) (PreH5 : ((0 : Int) <= n2)) (PreH6 : ((0 : Int) <= src)) (PreH7 : ((src + (n * sizeof(PTR))) <= 18446744073709551615)) (PreH8 : ((0 : Int) <= dest)) (PreH9 : ((dest + (n * sizeof(PTR))) <= 18446744073709551615)) (PreH10 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH11 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)))
|--
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= n1) ” &&
  “ ((0 : Int) <= n2) ” &&
  “ ((0 : Int) <= src) ” &&
  “ ((src + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ((0 : Int) <= dest) ” &&
  “ ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ (src <= dest) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2) ” &&
  “ ((unsigned_last_nbits ((dest - src)) (64)) < n) ” &&
  “ (n ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= n1) ” &&
  “ ((0 : Int) <= n2) ” &&
  “ ((0 : Int) <= src) ” &&
  “ ((src + (n * sizeof(PTR))) <= 18446744073709551615) ” &&
  “ ((0 : Int) <= dest) ” &&
  “ ((dest + (n * sizeof(PTR))) <= 18446744073709551615) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2) ”
  &&  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)))

noncomputable def memmove_partial_solve_wit_2 : Prop := memmove_partial_solve_wit_2_pure -> memmove_partial_solve_wit_2_aux

noncomputable def memmove_byte_memory_spec_entail_empty_copy : Prop :=
  forall (dest : Int) (src : Int) (n : Int) ,
  (“ (n = (0 : Int)) ”
  &&  emp)
|--
  EX b1 : Int,
  EX n1 : Int,
  EX b2 : Int,
  EX n2 : Int,
  EX m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ,
  ((“ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= n1) ” &&
  “ ((0 : Int) <= n2) ” &&
  “ (n = (0 : Int)) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2) ”
  &&  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m))))
  ||
  (“ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= n1) ” &&
  “ ((0 : Int) <= n2) ” &&
  “ ((0 : Int) <= src) ” &&
  “ ((src + (n * sizeof(PTR))) <= 18446744073709551615) ” &&
  “ ((0 : Int) <= dest) ” &&
  “ ((dest + (n * sizeof(PTR))) <= 18446744073709551615) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2) ”
  &&  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)))))
  **
  (ALL retval : Int,
  (“ (retval = dest) ”
  &&  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n)))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n))))))
  -*
  (“ (retval = dest) ”
  &&  emp))

noncomputable def memmove_byte_memory_spec_entail_same_range : Prop :=
  forall (xs : (List Int)) (dest : Int) (src : Int) (n : Int) ,
  (“ ((0 : Int) <= n) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (dest = src) ” &&
  “ ((0 : Int) <= src) ” &&
  “ (src <= (18446744073709551615 - n)) ”
  &&  (ucharArray.full src n xs))
|--
  EX b1 : Int,
  EX n1 : Int,
  EX b2 : Int,
  EX n2 : Int,
  EX m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ,
  ((“ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= n1) ” &&
  “ ((0 : Int) <= n2) ” &&
  “ (n = (0 : Int)) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2) ”
  &&  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m))))
  ||
  (“ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= n1) ” &&
  “ ((0 : Int) <= n2) ” &&
  “ ((0 : Int) <= src) ” &&
  “ ((src + (n * sizeof(PTR))) <= 18446744073709551615) ” &&
  “ ((0 : Int) <= dest) ” &&
  “ ((dest + (n * sizeof(PTR))) <= 18446744073709551615) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2) ”
  &&  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)))))
  **
  (ALL retval : Int,
  (“ (retval = dest) ”
  &&  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n)))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n))))))
  -*
  (“ (retval = dest) ”
  &&  (ucharArray.full src n xs)))

noncomputable def memmove_byte_memory_spec_entail_right_overlap : Prop :=
  forall (xs : (List Int)) (h : Int) (dest : Int) (src : Int) (n : Int) ,
  (“ (((@Zlength Int) (xs)) = n) ” &&
  “ ((0 : Int) < h) ” &&
  “ (h < n) ” &&
  “ (dest = (src + (h * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) <= src) ” &&
  “ (dest <= (18446744073709551615 - n)) ”
  &&  (ucharArray.full src n xs)
  ** (ucharArray.undef_full (src + (n * sizeof(UCHAR))) h))
|--
  EX b1 : Int,
  EX n1 : Int,
  EX b2 : Int,
  EX n2 : Int,
  EX m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ,
  ((“ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= n1) ” &&
  “ ((0 : Int) <= n2) ” &&
  “ (n = (0 : Int)) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2) ”
  &&  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m))))
  ||
  (“ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= n1) ” &&
  “ ((0 : Int) <= n2) ” &&
  “ ((0 : Int) <= src) ” &&
  “ ((src + (n * sizeof(PTR))) <= 18446744073709551615) ” &&
  “ ((0 : Int) <= dest) ” &&
  “ ((dest + (n * sizeof(PTR))) <= 18446744073709551615) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2) ”
  &&  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)))))
  **
  (ALL retval : Int,
  (“ (retval = dest) ”
  &&  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n)))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n))))))
  -*
  (“ (retval = dest) ”
  &&  (ucharArray.full src h ((@sublist Int) ((0 : Int)) (h) (xs)))
  ** (ucharArray.full dest n xs)))

noncomputable def memmove_byte_memory_spec_entail_left_overlap : Prop :=
  forall (xs : (List Int)) (h : Int) (dest : Int) (src : Int) (n : Int) ,
  (“ (((@Zlength Int) (xs)) = n) ” &&
  “ ((0 : Int) < h) ” &&
  “ (h < n) ” &&
  “ (src = (dest + (h * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) <= dest) ” &&
  “ (src <= (18446744073709551615 - n)) ”
  &&  (ucharArray.undef_full dest h)
  ** (ucharArray.full src n xs))
|--
  EX b1 : Int,
  EX n1 : Int,
  EX b2 : Int,
  EX n2 : Int,
  EX m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ,
  ((“ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= n1) ” &&
  “ ((0 : Int) <= n2) ” &&
  “ (n = (0 : Int)) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2) ”
  &&  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m))))
  ||
  (“ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= n1) ” &&
  “ ((0 : Int) <= n2) ” &&
  “ ((0 : Int) <= src) ” &&
  “ ((src + (n * sizeof(PTR))) <= 18446744073709551615) ” &&
  “ ((0 : Int) <= dest) ” &&
  “ ((dest + (n * sizeof(PTR))) <= 18446744073709551615) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2) ”
  &&  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)))))
  **
  (ALL retval : Int,
  (“ (retval = dest) ”
  &&  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n)))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n))))))
  -*
  (“ (retval = dest) ”
  &&  (ucharArray.full dest n xs)
  ** (ucharArray.full (dest + (n * sizeof(UCHAR))) h ((@sublist Int) ((n - h)) (n) (xs)))))

noncomputable def memmove_byte_memory_spec_entail_separated : Prop :=
  forall (xs : (List Int)) (dest : Int) (src : Int) (n : Int) ,
  (“ ((0 : Int) <= n) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ ((0 : Int) <= src) ” &&
  “ (src <= (18446744073709551615 - n)) ” &&
  “ ((0 : Int) <= dest) ” &&
  “ (dest <= (18446744073709551615 - n)) ”
  &&  (ucharArray.full src n xs)
  ** (ucharArray.undef_full dest n))
|--
  EX b1 : Int,
  EX n1 : Int,
  EX b2 : Int,
  EX n2 : Int,
  EX m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ,
  ((“ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= n1) ” &&
  “ ((0 : Int) <= n2) ” &&
  “ (n = (0 : Int)) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2) ”
  &&  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m))))
  ||
  (“ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= n1) ” &&
  “ ((0 : Int) <= n2) ” &&
  “ ((0 : Int) <= src) ” &&
  “ ((src + (n * sizeof(PTR))) <= 18446744073709551615) ” &&
  “ ((0 : Int) <= dest) ” &&
  “ ((dest + (n * sizeof(PTR))) <= 18446744073709551615) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2) ”
  &&  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)))))
  **
  (ALL retval : Int,
  (“ (retval = dest) ”
  &&  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n)))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n))))))
  -*
  (“ (retval = dest) ”
  &&  (ucharArray.full src n xs)
  ** (ucharArray.full dest n xs)))

noncomputable def mm_copy_forward_default_entail_direction_spec : Prop :=
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) ,
  (“ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= n1) ” &&
  “ ((0 : Int) <= n2) ” &&
  “ ((0 : Int) <= src) ” &&
  “ ((src + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ((0 : Int) <= dest) ” &&
  “ ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_contract_lib.mm_forward_ok  src dest n) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2) ”
  &&  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m))))
|--
  EX b1_2 : Int,
  EX n1_2 : Int,
  EX b2_2 : Int,
  EX n2_2 : Int,
  EX m_2 :  SimpleC.stdlib.glibc.memmove_model.mm_memory ,
  ((“ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= n1_2) ” &&
  “ ((0 : Int) <= n2_2) ” &&
  “ ((0 : Int) <= src) ” &&
  “ ((src + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ((0 : Int) <= dest) ” &&
  “ ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ (dest <= src) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1_2 n1_2 b2_2 n2_2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m_2 src dest n b1_2 n1_2 b2_2 n2_2) ”
  &&  (ucharArray.mixed_full b1_2 n1_2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1_2) (n1_2) (m_2)))
  ** (ucharArray.mixed_full b2_2 n2_2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2_2) (n2_2) (m_2))))
  ||
  (“ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= n1_2) ” &&
  “ ((0 : Int) <= n2_2) ” &&
  “ ((0 : Int) <= src) ” &&
  “ ((src + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ((0 : Int) <= dest) ” &&
  “ ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ((src + (n * sizeof(UCHAR))) <= dest) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1_2 n1_2 b2_2 n2_2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m_2 src dest n b1_2 n1_2 b2_2 n2_2) ”
  &&  (ucharArray.mixed_full b1_2 n1_2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1_2) (n1_2) (m_2)))
  ** (ucharArray.mixed_full b2_2 n2_2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2_2) (n2_2) (m_2)))))
  **
  (  ((ucharArray.mixed_full b1_2 n1_2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1_2) (n1_2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m_2) (src) (dest) (n)))))
  ** (ucharArray.mixed_full b2_2 n2_2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2_2) (n2_2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m_2) (src) (dest) (n))))))
  -*
  ((ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n)))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n)))))))


structure VC_Correct : Type where
  proof_of_memmove_safety_wit_1 : memmove_safety_wit_1
  proof_of_memmove_safety_wit_2 : memmove_safety_wit_2
  proof_of_memmove_safety_wit_3 : memmove_safety_wit_3
  proof_of_memmove_return_wit_1 : memmove_return_wit_1
  proof_of_memmove_return_wit_2 : memmove_return_wit_2
  proof_of_memmove_partial_solve_wit_1 : memmove_partial_solve_wit_1
  proof_of_memmove_partial_solve_wit_2 : memmove_partial_solve_wit_2
  proof_of_memmove_return_wit_3 : memmove_return_wit_3
  proof_of_memmove_return_wit_4 : memmove_return_wit_4
  proof_of_memmove_partial_solve_wit_1_pure : memmove_partial_solve_wit_1_pure
  proof_of_memmove_partial_solve_wit_2_pure : memmove_partial_solve_wit_2_pure
  proof_of_memmove_byte_memory_spec_entail_empty_copy : memmove_byte_memory_spec_entail_empty_copy
  proof_of_memmove_byte_memory_spec_entail_same_range : memmove_byte_memory_spec_entail_same_range
  proof_of_memmove_byte_memory_spec_entail_right_overlap : memmove_byte_memory_spec_entail_right_overlap
  proof_of_memmove_byte_memory_spec_entail_left_overlap : memmove_byte_memory_spec_entail_left_overlap
  proof_of_memmove_byte_memory_spec_entail_separated : memmove_byte_memory_spec_entail_separated
  proof_of_mm_copy_forward_default_entail_direction_spec : mm_copy_forward_default_entail_direction_spec

end SimpleC.stdlib.glibc.memmove_goal
