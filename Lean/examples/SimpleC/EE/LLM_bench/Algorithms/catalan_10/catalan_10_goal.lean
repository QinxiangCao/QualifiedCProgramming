import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Algorithms.catalan_10.catalan_10_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.catalan_10.catalan_10_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.catalan_10.catalan_10_lib
open scoped SimpleC SimpleC.SL.SAC CoqZ

local instance : SacContext := ⟨naive_C_Rules⟩

local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

private noncomputable abbrev charArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray
private noncomputable abbrev charArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray2
private noncomputable abbrev charArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray3
private noncomputable abbrev charPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharPtrArray2
private noncomputable abbrev ucharArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UCharArray
private noncomputable abbrev ucharArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UCharArray2
private noncomputable abbrev ucharArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UCharArray3
private noncomputable abbrev ucharPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UCharPtrArray2
private noncomputable abbrev shortArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).ShortArray
private noncomputable abbrev shortArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).ShortArray2
private noncomputable abbrev shortArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).ShortArray3
private noncomputable abbrev shortPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).ShortPtrArray2
private noncomputable abbrev ushortArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UShortArray
private noncomputable abbrev ushortArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UShortArray2
private noncomputable abbrev ushortArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UShortArray3
private noncomputable abbrev ushortPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UShortPtrArray2
private noncomputable abbrev intArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).IntArray
private noncomputable abbrev intArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).IntArray2
private noncomputable abbrev intArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).IntArray3
private noncomputable abbrev intPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).IntPtrArray2
private noncomputable abbrev uintArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UIntArray
private noncomputable abbrev uintArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UIntArray2
private noncomputable abbrev uintArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UIntArray3
private noncomputable abbrev uintPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UIntPtrArray2
private noncomputable abbrev int64Array := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int64Array
private noncomputable abbrev int64Array2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int64Array2
private noncomputable abbrev int64Array3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int64Array3
private noncomputable abbrev int64PtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int64PtrArray2
private noncomputable abbrev uint64Array := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt64Array
private noncomputable abbrev uint64Array2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt64Array2
private noncomputable abbrev uint64Array3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt64Array3
private noncomputable abbrev uint64PtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt64PtrArray2
private noncomputable abbrev boolArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).BoolArray
private noncomputable abbrev boolArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).BoolArray2
private noncomputable abbrev boolArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).BoolArray3
private noncomputable abbrev int128Array := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int128Array
private noncomputable abbrev int128Array2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int128Array2
private noncomputable abbrev int128Array3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int128Array3
private noncomputable abbrev uint128Array := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt128Array
private noncomputable abbrev uint128Array2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt128Array2
private noncomputable abbrev uint128Array3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt128Array3
private noncomputable abbrev floatArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).FloatArray
private noncomputable abbrev floatArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).FloatArray2
private noncomputable abbrev floatArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).FloatArray3
private noncomputable abbrev doubleArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).DoubleArray
private noncomputable abbrev doubleArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).DoubleArray2
private noncomputable abbrev doubleArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).DoubleArray3
private noncomputable abbrev longDoubleArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).LongDoubleArray
private noncomputable abbrev longDoubleArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).LongDoubleArray2
private noncomputable abbrev longDoubleArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).LongDoubleArray3
private noncomputable abbrev ptrArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).PtrArray
private noncomputable abbrev ptrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).PtrArray2
private noncomputable abbrev ptrArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).PtrArray3
private noncomputable abbrev ptrPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).PtrPtrArray2
private noncomputable abbrev store_string := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).store_string

private noncomputable abbrev store_stringLit := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).store_stringLit

noncomputable def catalan_10_safety_wit_1 : Prop :=
    ((( &( "c0" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def catalan_10_safety_wit_2 : Prop :=
    ((( &( "c1" ) )) # Int |->_)
  ** ((( &( "c0" ) )) # Int |-> (1))
|--
  “ (((1 * 2) ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def catalan_10_safety_wit_3 : Prop :=
    ((( &( "c1" ) )) # Int |->_)
  ** ((( &( "c0" ) )) # Int |-> (1))
|--
  “ ((1 * 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (1 * 2)) ”

noncomputable def catalan_10_safety_wit_4 : Prop :=
    ((( &( "c1" ) )) # Int |->_)
  ** ((( &( "c0" ) )) # Int |-> (1))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def catalan_10_safety_wit_5 : Prop :=
    ((( &( "c1" ) )) # Int |->_)
  ** ((( &( "c0" ) )) # Int |-> (1))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def catalan_10_safety_wit_6 : Prop :=
    ((( &( "c2" ) )) # Int |->_)
  ** ((( &( "c1" ) )) # Int |-> ((Z.quot (1 * 2) 2)))
  ** ((( &( "c0" ) )) # Int |-> (1))
|--
  “ ((((Z.quot (1 * 2) 2) * 6) ≠ (INT_MIN)) ∨ (3 ≠ (-1))) ” &&
  “ (3 ≠ (0 : Int)) ”

noncomputable def catalan_10_safety_wit_7 : Prop :=
    ((( &( "c2" ) )) # Int |->_)
  ** ((( &( "c1" ) )) # Int |-> ((Z.quot (1 * 2) 2)))
  ** ((( &( "c0" ) )) # Int |-> (1))
|--
  “ (((Z.quot (1 * 2) 2) * 6) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot (1 * 2) 2) * 6)) ”

noncomputable def catalan_10_safety_wit_8 : Prop :=
    ((( &( "c2" ) )) # Int |->_)
  ** ((( &( "c1" ) )) # Int |-> ((Z.quot (1 * 2) 2)))
  ** ((( &( "c0" ) )) # Int |-> (1))
|--
  “ (6 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 6) ”

noncomputable def catalan_10_safety_wit_9 : Prop :=
    ((( &( "c2" ) )) # Int |->_)
  ** ((( &( "c1" ) )) # Int |-> ((Z.quot (1 * 2) 2)))
  ** ((( &( "c0" ) )) # Int |-> (1))
|--
  “ (3 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 3) ”

noncomputable def catalan_10_safety_wit_10 : Prop :=
    ((( &( "c3" ) )) # Int |->_)
  ** ((( &( "c2" ) )) # Int |-> ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3)))
  ** ((( &( "c1" ) )) # Int |-> ((Z.quot (1 * 2) 2)))
  ** ((( &( "c0" ) )) # Int |-> (1))
|--
  “ ((((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) ≠ (INT_MIN)) ∨ (4 ≠ (-1))) ” &&
  “ (4 ≠ (0 : Int)) ”

noncomputable def catalan_10_safety_wit_11 : Prop :=
    ((( &( "c3" ) )) # Int |->_)
  ** ((( &( "c2" ) )) # Int |-> ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3)))
  ** ((( &( "c1" ) )) # Int |-> ((Z.quot (1 * 2) 2)))
  ** ((( &( "c0" ) )) # Int |-> (1))
|--
  “ (((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10)) ”

noncomputable def catalan_10_safety_wit_12 : Prop :=
    ((( &( "c3" ) )) # Int |->_)
  ** ((( &( "c2" ) )) # Int |-> ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3)))
  ** ((( &( "c1" ) )) # Int |-> ((Z.quot (1 * 2) 2)))
  ** ((( &( "c0" ) )) # Int |-> (1))
|--
  “ (10 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 10) ”

noncomputable def catalan_10_safety_wit_13 : Prop :=
    ((( &( "c3" ) )) # Int |->_)
  ** ((( &( "c2" ) )) # Int |-> ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3)))
  ** ((( &( "c1" ) )) # Int |-> ((Z.quot (1 * 2) 2)))
  ** ((( &( "c0" ) )) # Int |-> (1))
|--
  “ (4 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 4) ”

noncomputable def catalan_10_safety_wit_14 : Prop :=
    ((( &( "c4" ) )) # Int |->_)
  ** ((( &( "c3" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4)))
  ** ((( &( "c2" ) )) # Int |-> ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3)))
  ** ((( &( "c1" ) )) # Int |-> ((Z.quot (1 * 2) 2)))
  ** ((( &( "c0" ) )) # Int |-> (1))
|--
  “ ((((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) ≠ (INT_MIN)) ∨ (5 ≠ (-1))) ” &&
  “ (5 ≠ (0 : Int)) ”

noncomputable def catalan_10_safety_wit_15 : Prop :=
    ((( &( "c4" ) )) # Int |->_)
  ** ((( &( "c3" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4)))
  ** ((( &( "c2" ) )) # Int |-> ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3)))
  ** ((( &( "c1" ) )) # Int |-> ((Z.quot (1 * 2) 2)))
  ** ((( &( "c0" ) )) # Int |-> (1))
|--
  “ (((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14)) ”

noncomputable def catalan_10_safety_wit_16 : Prop :=
    ((( &( "c4" ) )) # Int |->_)
  ** ((( &( "c3" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4)))
  ** ((( &( "c2" ) )) # Int |-> ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3)))
  ** ((( &( "c1" ) )) # Int |-> ((Z.quot (1 * 2) 2)))
  ** ((( &( "c0" ) )) # Int |-> (1))
|--
  “ (14 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 14) ”

noncomputable def catalan_10_safety_wit_17 : Prop :=
    ((( &( "c4" ) )) # Int |->_)
  ** ((( &( "c3" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4)))
  ** ((( &( "c2" ) )) # Int |-> ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3)))
  ** ((( &( "c1" ) )) # Int |-> ((Z.quot (1 * 2) 2)))
  ** ((( &( "c0" ) )) # Int |-> (1))
|--
  “ (5 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 5) ”

noncomputable def catalan_10_safety_wit_18 : Prop :=
    ((( &( "c5" ) )) # Int |->_)
  ** ((( &( "c4" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5)))
  ** ((( &( "c3" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4)))
  ** ((( &( "c2" ) )) # Int |-> ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3)))
  ** ((( &( "c1" ) )) # Int |-> ((Z.quot (1 * 2) 2)))
  ** ((( &( "c0" ) )) # Int |-> (1))
|--
  “ ((((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) ≠ (INT_MIN)) ∨ (6 ≠ (-1))) ” &&
  “ (6 ≠ (0 : Int)) ”

noncomputable def catalan_10_safety_wit_19 : Prop :=
    ((( &( "c5" ) )) # Int |->_)
  ** ((( &( "c4" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5)))
  ** ((( &( "c3" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4)))
  ** ((( &( "c2" ) )) # Int |-> ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3)))
  ** ((( &( "c1" ) )) # Int |-> ((Z.quot (1 * 2) 2)))
  ** ((( &( "c0" ) )) # Int |-> (1))
|--
  “ (((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18)) ”

noncomputable def catalan_10_safety_wit_20 : Prop :=
    ((( &( "c5" ) )) # Int |->_)
  ** ((( &( "c4" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5)))
  ** ((( &( "c3" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4)))
  ** ((( &( "c2" ) )) # Int |-> ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3)))
  ** ((( &( "c1" ) )) # Int |-> ((Z.quot (1 * 2) 2)))
  ** ((( &( "c0" ) )) # Int |-> (1))
|--
  “ (18 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 18) ”

noncomputable def catalan_10_safety_wit_21 : Prop :=
    ((( &( "c5" ) )) # Int |->_)
  ** ((( &( "c4" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5)))
  ** ((( &( "c3" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4)))
  ** ((( &( "c2" ) )) # Int |-> ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3)))
  ** ((( &( "c1" ) )) # Int |-> ((Z.quot (1 * 2) 2)))
  ** ((( &( "c0" ) )) # Int |-> (1))
|--
  “ (6 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 6) ”

noncomputable def catalan_10_safety_wit_22 : Prop :=
    ((( &( "c6" ) )) # Int |->_)
  ** ((( &( "c5" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6)))
  ** ((( &( "c4" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5)))
  ** ((( &( "c3" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4)))
  ** ((( &( "c2" ) )) # Int |-> ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3)))
  ** ((( &( "c1" ) )) # Int |-> ((Z.quot (1 * 2) 2)))
  ** ((( &( "c0" ) )) # Int |-> (1))
|--
  “ ((((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) ≠ (INT_MIN)) ∨ (7 ≠ (-1))) ” &&
  “ (7 ≠ (0 : Int)) ”

noncomputable def catalan_10_safety_wit_23 : Prop :=
    ((( &( "c6" ) )) # Int |->_)
  ** ((( &( "c5" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6)))
  ** ((( &( "c4" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5)))
  ** ((( &( "c3" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4)))
  ** ((( &( "c2" ) )) # Int |-> ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3)))
  ** ((( &( "c1" ) )) # Int |-> ((Z.quot (1 * 2) 2)))
  ** ((( &( "c0" ) )) # Int |-> (1))
|--
  “ (((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22)) ”

noncomputable def catalan_10_safety_wit_24 : Prop :=
    ((( &( "c6" ) )) # Int |->_)
  ** ((( &( "c5" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6)))
  ** ((( &( "c4" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5)))
  ** ((( &( "c3" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4)))
  ** ((( &( "c2" ) )) # Int |-> ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3)))
  ** ((( &( "c1" ) )) # Int |-> ((Z.quot (1 * 2) 2)))
  ** ((( &( "c0" ) )) # Int |-> (1))
|--
  “ (22 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 22) ”

noncomputable def catalan_10_safety_wit_25 : Prop :=
    ((( &( "c6" ) )) # Int |->_)
  ** ((( &( "c5" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6)))
  ** ((( &( "c4" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5)))
  ** ((( &( "c3" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4)))
  ** ((( &( "c2" ) )) # Int |-> ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3)))
  ** ((( &( "c1" ) )) # Int |-> ((Z.quot (1 * 2) 2)))
  ** ((( &( "c0" ) )) # Int |-> (1))
|--
  “ (7 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 7) ”

noncomputable def catalan_10_safety_wit_26 : Prop :=
    ((( &( "c7" ) )) # Int |->_)
  ** ((( &( "c6" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7)))
  ** ((( &( "c5" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6)))
  ** ((( &( "c4" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5)))
  ** ((( &( "c3" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4)))
  ** ((( &( "c2" ) )) # Int |-> ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3)))
  ** ((( &( "c1" ) )) # Int |-> ((Z.quot (1 * 2) 2)))
  ** ((( &( "c0" ) )) # Int |-> (1))
|--
  “ ((((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7) * 26) ≠ (INT_MIN)) ∨ (8 ≠ (-1))) ” &&
  “ (8 ≠ (0 : Int)) ”

noncomputable def catalan_10_safety_wit_27 : Prop :=
    ((( &( "c7" ) )) # Int |->_)
  ** ((( &( "c6" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7)))
  ** ((( &( "c5" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6)))
  ** ((( &( "c4" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5)))
  ** ((( &( "c3" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4)))
  ** ((( &( "c2" ) )) # Int |-> ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3)))
  ** ((( &( "c1" ) )) # Int |-> ((Z.quot (1 * 2) 2)))
  ** ((( &( "c0" ) )) # Int |-> (1))
|--
  “ (((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7) * 26) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7) * 26)) ”

noncomputable def catalan_10_safety_wit_28 : Prop :=
    ((( &( "c7" ) )) # Int |->_)
  ** ((( &( "c6" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7)))
  ** ((( &( "c5" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6)))
  ** ((( &( "c4" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5)))
  ** ((( &( "c3" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4)))
  ** ((( &( "c2" ) )) # Int |-> ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3)))
  ** ((( &( "c1" ) )) # Int |-> ((Z.quot (1 * 2) 2)))
  ** ((( &( "c0" ) )) # Int |-> (1))
|--
  “ (26 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 26) ”

noncomputable def catalan_10_safety_wit_29 : Prop :=
    ((( &( "c7" ) )) # Int |->_)
  ** ((( &( "c6" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7)))
  ** ((( &( "c5" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6)))
  ** ((( &( "c4" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5)))
  ** ((( &( "c3" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4)))
  ** ((( &( "c2" ) )) # Int |-> ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3)))
  ** ((( &( "c1" ) )) # Int |-> ((Z.quot (1 * 2) 2)))
  ** ((( &( "c0" ) )) # Int |-> (1))
|--
  “ (8 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 8) ”

noncomputable def catalan_10_safety_wit_30 : Prop :=
    ((( &( "c8" ) )) # Int |->_)
  ** ((( &( "c7" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7) * 26) 8)))
  ** ((( &( "c6" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7)))
  ** ((( &( "c5" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6)))
  ** ((( &( "c4" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5)))
  ** ((( &( "c3" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4)))
  ** ((( &( "c2" ) )) # Int |-> ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3)))
  ** ((( &( "c1" ) )) # Int |-> ((Z.quot (1 * 2) 2)))
  ** ((( &( "c0" ) )) # Int |-> (1))
|--
  “ ((((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7) * 26) 8) * 30) ≠ (INT_MIN)) ∨ (9 ≠ (-1))) ” &&
  “ (9 ≠ (0 : Int)) ”

noncomputable def catalan_10_safety_wit_31 : Prop :=
    ((( &( "c8" ) )) # Int |->_)
  ** ((( &( "c7" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7) * 26) 8)))
  ** ((( &( "c6" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7)))
  ** ((( &( "c5" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6)))
  ** ((( &( "c4" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5)))
  ** ((( &( "c3" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4)))
  ** ((( &( "c2" ) )) # Int |-> ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3)))
  ** ((( &( "c1" ) )) # Int |-> ((Z.quot (1 * 2) 2)))
  ** ((( &( "c0" ) )) # Int |-> (1))
|--
  “ (((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7) * 26) 8) * 30) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7) * 26) 8) * 30)) ”

noncomputable def catalan_10_safety_wit_32 : Prop :=
    ((( &( "c8" ) )) # Int |->_)
  ** ((( &( "c7" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7) * 26) 8)))
  ** ((( &( "c6" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7)))
  ** ((( &( "c5" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6)))
  ** ((( &( "c4" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5)))
  ** ((( &( "c3" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4)))
  ** ((( &( "c2" ) )) # Int |-> ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3)))
  ** ((( &( "c1" ) )) # Int |-> ((Z.quot (1 * 2) 2)))
  ** ((( &( "c0" ) )) # Int |-> (1))
|--
  “ (30 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 30) ”

noncomputable def catalan_10_safety_wit_33 : Prop :=
    ((( &( "c8" ) )) # Int |->_)
  ** ((( &( "c7" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7) * 26) 8)))
  ** ((( &( "c6" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7)))
  ** ((( &( "c5" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6)))
  ** ((( &( "c4" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5)))
  ** ((( &( "c3" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4)))
  ** ((( &( "c2" ) )) # Int |-> ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3)))
  ** ((( &( "c1" ) )) # Int |-> ((Z.quot (1 * 2) 2)))
  ** ((( &( "c0" ) )) # Int |-> (1))
|--
  “ (9 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 9) ”

noncomputable def catalan_10_safety_wit_34 : Prop :=
    ((( &( "c9" ) )) # Int |->_)
  ** ((( &( "c8" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7) * 26) 8) * 30) 9)))
  ** ((( &( "c7" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7) * 26) 8)))
  ** ((( &( "c6" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7)))
  ** ((( &( "c5" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6)))
  ** ((( &( "c4" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5)))
  ** ((( &( "c3" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4)))
  ** ((( &( "c2" ) )) # Int |-> ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3)))
  ** ((( &( "c1" ) )) # Int |-> ((Z.quot (1 * 2) 2)))
  ** ((( &( "c0" ) )) # Int |-> (1))
|--
  “ ((((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7) * 26) 8) * 30) 9) * 34) ≠ (INT_MIN)) ∨ (10 ≠ (-1))) ” &&
  “ (10 ≠ (0 : Int)) ”

noncomputable def catalan_10_safety_wit_35 : Prop :=
    ((( &( "c9" ) )) # Int |->_)
  ** ((( &( "c8" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7) * 26) 8) * 30) 9)))
  ** ((( &( "c7" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7) * 26) 8)))
  ** ((( &( "c6" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7)))
  ** ((( &( "c5" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6)))
  ** ((( &( "c4" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5)))
  ** ((( &( "c3" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4)))
  ** ((( &( "c2" ) )) # Int |-> ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3)))
  ** ((( &( "c1" ) )) # Int |-> ((Z.quot (1 * 2) 2)))
  ** ((( &( "c0" ) )) # Int |-> (1))
|--
  “ (((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7) * 26) 8) * 30) 9) * 34) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7) * 26) 8) * 30) 9) * 34)) ”

noncomputable def catalan_10_safety_wit_36 : Prop :=
    ((( &( "c9" ) )) # Int |->_)
  ** ((( &( "c8" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7) * 26) 8) * 30) 9)))
  ** ((( &( "c7" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7) * 26) 8)))
  ** ((( &( "c6" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7)))
  ** ((( &( "c5" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6)))
  ** ((( &( "c4" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5)))
  ** ((( &( "c3" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4)))
  ** ((( &( "c2" ) )) # Int |-> ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3)))
  ** ((( &( "c1" ) )) # Int |-> ((Z.quot (1 * 2) 2)))
  ** ((( &( "c0" ) )) # Int |-> (1))
|--
  “ (34 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 34) ”

noncomputable def catalan_10_safety_wit_37 : Prop :=
    ((( &( "c9" ) )) # Int |->_)
  ** ((( &( "c8" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7) * 26) 8) * 30) 9)))
  ** ((( &( "c7" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7) * 26) 8)))
  ** ((( &( "c6" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7)))
  ** ((( &( "c5" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6)))
  ** ((( &( "c4" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5)))
  ** ((( &( "c3" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4)))
  ** ((( &( "c2" ) )) # Int |-> ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3)))
  ** ((( &( "c1" ) )) # Int |-> ((Z.quot (1 * 2) 2)))
  ** ((( &( "c0" ) )) # Int |-> (1))
|--
  “ (10 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 10) ”

noncomputable def catalan_10_safety_wit_38 : Prop :=
    ((( &( "c10" ) )) # Int |->_)
  ** ((( &( "c9" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7) * 26) 8) * 30) 9) * 34) 10)))
  ** ((( &( "c8" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7) * 26) 8) * 30) 9)))
  ** ((( &( "c7" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7) * 26) 8)))
  ** ((( &( "c6" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7)))
  ** ((( &( "c5" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6)))
  ** ((( &( "c4" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5)))
  ** ((( &( "c3" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4)))
  ** ((( &( "c2" ) )) # Int |-> ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3)))
  ** ((( &( "c1" ) )) # Int |-> ((Z.quot (1 * 2) 2)))
  ** ((( &( "c0" ) )) # Int |-> (1))
|--
  “ ((((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7) * 26) 8) * 30) 9) * 34) 10) * 38) ≠ (INT_MIN)) ∨ (11 ≠ (-1))) ” &&
  “ (11 ≠ (0 : Int)) ”

noncomputable def catalan_10_safety_wit_39 : Prop :=
    ((( &( "c10" ) )) # Int |->_)
  ** ((( &( "c9" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7) * 26) 8) * 30) 9) * 34) 10)))
  ** ((( &( "c8" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7) * 26) 8) * 30) 9)))
  ** ((( &( "c7" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7) * 26) 8)))
  ** ((( &( "c6" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7)))
  ** ((( &( "c5" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6)))
  ** ((( &( "c4" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5)))
  ** ((( &( "c3" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4)))
  ** ((( &( "c2" ) )) # Int |-> ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3)))
  ** ((( &( "c1" ) )) # Int |-> ((Z.quot (1 * 2) 2)))
  ** ((( &( "c0" ) )) # Int |-> (1))
|--
  “ (((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7) * 26) 8) * 30) 9) * 34) 10) * 38) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7) * 26) 8) * 30) 9) * 34) 10) * 38)) ”

noncomputable def catalan_10_safety_wit_40 : Prop :=
    ((( &( "c10" ) )) # Int |->_)
  ** ((( &( "c9" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7) * 26) 8) * 30) 9) * 34) 10)))
  ** ((( &( "c8" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7) * 26) 8) * 30) 9)))
  ** ((( &( "c7" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7) * 26) 8)))
  ** ((( &( "c6" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7)))
  ** ((( &( "c5" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6)))
  ** ((( &( "c4" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5)))
  ** ((( &( "c3" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4)))
  ** ((( &( "c2" ) )) # Int |-> ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3)))
  ** ((( &( "c1" ) )) # Int |-> ((Z.quot (1 * 2) 2)))
  ** ((( &( "c0" ) )) # Int |-> (1))
|--
  “ (38 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 38) ”

noncomputable def catalan_10_safety_wit_41 : Prop :=
    ((( &( "c10" ) )) # Int |->_)
  ** ((( &( "c9" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7) * 26) 8) * 30) 9) * 34) 10)))
  ** ((( &( "c8" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7) * 26) 8) * 30) 9)))
  ** ((( &( "c7" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7) * 26) 8)))
  ** ((( &( "c6" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7)))
  ** ((( &( "c5" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6)))
  ** ((( &( "c4" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5)))
  ** ((( &( "c3" ) )) # Int |-> ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4)))
  ** ((( &( "c2" ) )) # Int |-> ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3)))
  ** ((( &( "c1" ) )) # Int |-> ((Z.quot (1 * 2) 2)))
  ** ((( &( "c0" ) )) # Int |-> (1))
|--
  “ (11 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 11) ”

noncomputable def catalan_10_return_wit_1 : Prop :=
  (
  TT && emp 
|--
  “ ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7) * 26) 8) * 30) 9) * 34) 10) * 38) 11) = (catalan (10))) ”
  &&  emp
) ∨
(
  TT && emp 
|--
  “ ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7) * 26) 8) * 30) 9) * 34) 10) * 38) 11) = (catalan (10))) ”
  &&  emp
)

noncomputable def catalan_10_return_wit_1_split_goal_1 : Prop :=
    ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot ((Z.quot (1 * 2) 2) * 6) 3) * 10) 4) * 14) 5) * 18) 6) * 22) 7) * 26) 8) * 30) 9) * 34) 10) * 38) 11) = (catalan (10)))


structure VC_Correct : Type where
  proof_of_catalan_10_safety_wit_1 : catalan_10_safety_wit_1
  proof_of_catalan_10_safety_wit_2 : catalan_10_safety_wit_2
  proof_of_catalan_10_safety_wit_3 : catalan_10_safety_wit_3
  proof_of_catalan_10_safety_wit_4 : catalan_10_safety_wit_4
  proof_of_catalan_10_safety_wit_5 : catalan_10_safety_wit_5
  proof_of_catalan_10_safety_wit_6 : catalan_10_safety_wit_6
  proof_of_catalan_10_safety_wit_7 : catalan_10_safety_wit_7
  proof_of_catalan_10_safety_wit_8 : catalan_10_safety_wit_8
  proof_of_catalan_10_safety_wit_9 : catalan_10_safety_wit_9
  proof_of_catalan_10_safety_wit_10 : catalan_10_safety_wit_10
  proof_of_catalan_10_safety_wit_11 : catalan_10_safety_wit_11
  proof_of_catalan_10_safety_wit_12 : catalan_10_safety_wit_12
  proof_of_catalan_10_safety_wit_13 : catalan_10_safety_wit_13
  proof_of_catalan_10_safety_wit_14 : catalan_10_safety_wit_14
  proof_of_catalan_10_safety_wit_15 : catalan_10_safety_wit_15
  proof_of_catalan_10_safety_wit_16 : catalan_10_safety_wit_16
  proof_of_catalan_10_safety_wit_17 : catalan_10_safety_wit_17
  proof_of_catalan_10_safety_wit_18 : catalan_10_safety_wit_18
  proof_of_catalan_10_safety_wit_19 : catalan_10_safety_wit_19
  proof_of_catalan_10_safety_wit_20 : catalan_10_safety_wit_20
  proof_of_catalan_10_safety_wit_21 : catalan_10_safety_wit_21
  proof_of_catalan_10_safety_wit_22 : catalan_10_safety_wit_22
  proof_of_catalan_10_safety_wit_23 : catalan_10_safety_wit_23
  proof_of_catalan_10_safety_wit_24 : catalan_10_safety_wit_24
  proof_of_catalan_10_safety_wit_25 : catalan_10_safety_wit_25
  proof_of_catalan_10_safety_wit_26 : catalan_10_safety_wit_26
  proof_of_catalan_10_safety_wit_27 : catalan_10_safety_wit_27
  proof_of_catalan_10_safety_wit_28 : catalan_10_safety_wit_28
  proof_of_catalan_10_safety_wit_29 : catalan_10_safety_wit_29
  proof_of_catalan_10_safety_wit_30 : catalan_10_safety_wit_30
  proof_of_catalan_10_safety_wit_31 : catalan_10_safety_wit_31
  proof_of_catalan_10_safety_wit_32 : catalan_10_safety_wit_32
  proof_of_catalan_10_safety_wit_33 : catalan_10_safety_wit_33
  proof_of_catalan_10_safety_wit_34 : catalan_10_safety_wit_34
  proof_of_catalan_10_safety_wit_35 : catalan_10_safety_wit_35
  proof_of_catalan_10_safety_wit_36 : catalan_10_safety_wit_36
  proof_of_catalan_10_safety_wit_37 : catalan_10_safety_wit_37
  proof_of_catalan_10_safety_wit_38 : catalan_10_safety_wit_38
  proof_of_catalan_10_safety_wit_39 : catalan_10_safety_wit_39
  proof_of_catalan_10_safety_wit_40 : catalan_10_safety_wit_40
  proof_of_catalan_10_safety_wit_41 : catalan_10_safety_wit_41
  proof_of_catalan_10_return_wit_1 : catalan_10_return_wit_1

end SimpleC.EE.LLM_bench.Algorithms.catalan_10.catalan_10_goal
