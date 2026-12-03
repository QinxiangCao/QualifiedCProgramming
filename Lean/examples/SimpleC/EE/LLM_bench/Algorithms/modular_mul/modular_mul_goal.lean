import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_goal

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

noncomputable def modular_mul_safety_wit_1 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) ,
forall (PreH1 : (((0 : Int) - modulus) < a)) (PreH2 : (a < modulus)) (PreH3 : (INT_MIN < b)) (PreH4 : (b <= INT_MAX)) (PreH5 : ((0 : Int) < modulus)) (PreH6 : ((modulus * 2) <= INT_MAX)) ,
  ((( &( "res" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "modulus" ) )) # Int |-> (modulus))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def modular_mul_safety_wit_2 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) ,
forall (PreH1 : (((0 : Int) - modulus) < a)) (PreH2 : (a < modulus)) (PreH3 : (INT_MIN < b)) (PreH4 : (b <= INT_MAX)) (PreH5 : ((0 : Int) < modulus)) (PreH6 : ((modulus * 2) <= INT_MAX)) ,
  ((( &( "flag" ) )) # Int |->_)
  ** ((( &( "res" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "modulus" ) )) # Int |-> (modulus))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def modular_mul_safety_wit_3 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) ,
forall (PreH1 : (((0 : Int) - modulus) < a)) (PreH2 : (a < modulus)) (PreH3 : (INT_MIN < b)) (PreH4 : (b <= INT_MAX)) (PreH5 : ((0 : Int) < modulus)) (PreH6 : ((modulus * 2) <= INT_MAX)) ,
  ((( &( "flag" ) )) # Int |-> (1))
  ** ((( &( "res" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "modulus" ) )) # Int |-> (modulus))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def modular_mul_safety_wit_4 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) ,
forall (PreH1 : (b < (0 : Int))) (PreH2 : (((0 : Int) - modulus) < a)) (PreH3 : (a < modulus)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : ((0 : Int) < modulus)) (PreH7 : ((modulus * 2) <= INT_MAX)) ,
  ((( &( "flag" ) )) # Int |-> (1))
  ** ((( &( "res" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "modulus" ) )) # Int |-> (modulus))
|--
  “ (b ≠ (INT_MIN)) ”

noncomputable def modular_mul_safety_wit_5 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) ,
forall (PreH1 : (b < (0 : Int))) (PreH2 : (((0 : Int) - modulus) < a)) (PreH3 : (a < modulus)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : ((0 : Int) < modulus)) (PreH7 : ((modulus * 2) <= INT_MAX)) ,
  ((( &( "flag" ) )) # Int |-> (1))
  ** ((( &( "res" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> ((-b)))
  ** ((( &( "modulus" ) )) # Int |-> (modulus))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def modular_mul_safety_wit_6 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) ,
forall (PreH1 : (b < (0 : Int))) (PreH2 : (((0 : Int) - modulus) < a)) (PreH3 : (a < modulus)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : ((0 : Int) < modulus)) (PreH7 : ((modulus * 2) <= INT_MAX)) ,
  ((( &( "flag" ) )) # Int |-> (1))
  ** ((( &( "res" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> ((-b)))
  ** ((( &( "modulus" ) )) # Int |-> (modulus))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def modular_mul_safety_wit_7 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((0 : Int) < modulus)) (PreH2 : ((modulus * 2) <= INT_MAX)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= INT_MAX)) (PreH5 : (flag = ((0 : Int) - 1))) (PreH6 : (((0 : Int) - modulus) < a_2)) (PreH7 : (a_2 < modulus)) (PreH8 : (((0 : Int) - modulus) < res)) (PreH9 : (res < modulus)) (PreH10 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> (res))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def modular_mul_safety_wit_8 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((0 : Int) < modulus)) (PreH2 : ((modulus * 2) <= INT_MAX)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= INT_MAX)) (PreH5 : (flag = 1)) (PreH6 : (((0 : Int) - modulus) < a_2)) (PreH7 : (a_2 < modulus)) (PreH8 : (((0 : Int) - modulus) < res)) (PreH9 : (res < modulus)) (PreH10 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> (res))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def modular_mul_safety_wit_9 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : (b_2 > (0 : Int))) (PreH2 : ((0 : Int) < modulus)) (PreH3 : ((modulus * 2) <= INT_MAX)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 <= INT_MAX)) (PreH6 : (flag = 1)) (PreH7 : (((0 : Int) - modulus) < a_2)) (PreH8 : (a_2 < modulus)) (PreH9 : (((0 : Int) - modulus) < res)) (PreH10 : (res < modulus)) (PreH11 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> (res))
|--
  “ ((b_2 ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def modular_mul_safety_wit_10 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : (b_2 > (0 : Int))) (PreH2 : ((0 : Int) < modulus)) (PreH3 : ((modulus * 2) <= INT_MAX)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 <= INT_MAX)) (PreH6 : (flag = ((0 : Int) - 1))) (PreH7 : (((0 : Int) - modulus) < a_2)) (PreH8 : (a_2 < modulus)) (PreH9 : (((0 : Int) - modulus) < res)) (PreH10 : (res < modulus)) (PreH11 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> (res))
|--
  “ ((b_2 ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def modular_mul_safety_wit_11 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : (b_2 > (0 : Int))) (PreH2 : ((0 : Int) < modulus)) (PreH3 : ((modulus * 2) <= INT_MAX)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 <= INT_MAX)) (PreH6 : (flag = ((0 : Int) - 1))) (PreH7 : (((0 : Int) - modulus) < a_2)) (PreH8 : (a_2 < modulus)) (PreH9 : (((0 : Int) - modulus) < res)) (PreH10 : (res < modulus)) (PreH11 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> (res))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def modular_mul_safety_wit_12 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : (b_2 > (0 : Int))) (PreH2 : ((0 : Int) < modulus)) (PreH3 : ((modulus * 2) <= INT_MAX)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 <= INT_MAX)) (PreH6 : (flag = 1)) (PreH7 : (((0 : Int) - modulus) < a_2)) (PreH8 : (a_2 < modulus)) (PreH9 : (((0 : Int) - modulus) < res)) (PreH10 : (res < modulus)) (PreH11 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> (res))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def modular_mul_safety_wit_13 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : (b_2 > (0 : Int))) (PreH2 : ((0 : Int) < modulus)) (PreH3 : ((modulus * 2) <= INT_MAX)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 <= INT_MAX)) (PreH6 : (flag = ((0 : Int) - 1))) (PreH7 : (((0 : Int) - modulus) < a_2)) (PreH8 : (a_2 < modulus)) (PreH9 : (((0 : Int) - modulus) < res)) (PreH10 : (res < modulus)) (PreH11 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> (res))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def modular_mul_safety_wit_14 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : (b_2 > (0 : Int))) (PreH2 : ((0 : Int) < modulus)) (PreH3 : ((modulus * 2) <= INT_MAX)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 <= INT_MAX)) (PreH6 : (flag = 1)) (PreH7 : (((0 : Int) - modulus) < a_2)) (PreH8 : (a_2 < modulus)) (PreH9 : (((0 : Int) - modulus) < res)) (PreH10 : (res < modulus)) (PreH11 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> (res))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def modular_mul_safety_wit_15 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> (res))
|--
  “ (((res + a_2) ≠ (INT_MIN)) ∨ (modulus ≠ (-1))) ” &&
  “ (modulus ≠ (0 : Int)) ”

noncomputable def modular_mul_safety_wit_16 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> (res))
|--
  “ ((res + a_2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (res + a_2)) ”

noncomputable def modular_mul_safety_wit_17 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> (res))
|--
  “ (((res + a_2) ≠ (INT_MIN)) ∨ (modulus ≠ (-1))) ” &&
  “ (modulus ≠ (0 : Int)) ”

noncomputable def modular_mul_safety_wit_18 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> (res))
|--
  “ ((res + a_2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (res + a_2)) ”

noncomputable def modular_mul_safety_wit_19 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> ((Z.rem (res + a_2) modulus)))
|--
  “ ((b_2 ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def modular_mul_safety_wit_20 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> ((Z.rem (res + a_2) modulus)))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def modular_mul_safety_wit_21 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> ((Z.rem (res + a_2) modulus)))
|--
  “ ((b_2 ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def modular_mul_safety_wit_22 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> ((Z.rem (res + a_2) modulus)))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def modular_mul_safety_wit_23 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> (res))
|--
  “ ((b_2 ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def modular_mul_safety_wit_24 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> (res))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def modular_mul_safety_wit_25 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> (res))
|--
  “ ((b_2 ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def modular_mul_safety_wit_26 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> (res))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def modular_mul_safety_wit_27 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> ((Z.quot b_2 2)))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> ((Z.rem (res + a_2) modulus)))
|--
  “ (((a_2 + a_2) ≠ (INT_MIN)) ∨ (modulus ≠ (-1))) ” &&
  “ (modulus ≠ (0 : Int)) ”

noncomputable def modular_mul_safety_wit_28 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> ((Z.quot b_2 2)))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> ((Z.rem (res + a_2) modulus)))
|--
  “ ((a_2 + a_2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (a_2 + a_2)) ”

noncomputable def modular_mul_safety_wit_29 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> ((Z.quot b_2 2)))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> ((Z.rem (res + a_2) modulus)))
|--
  “ (((a_2 + a_2) ≠ (INT_MIN)) ∨ (modulus ≠ (-1))) ” &&
  “ (modulus ≠ (0 : Int)) ”

noncomputable def modular_mul_safety_wit_30 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> ((Z.quot b_2 2)))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> ((Z.rem (res + a_2) modulus)))
|--
  “ ((a_2 + a_2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (a_2 + a_2)) ”

noncomputable def modular_mul_safety_wit_31 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> ((Z.quot b_2 2)))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> (res))
|--
  “ (((a_2 + a_2) ≠ (INT_MIN)) ∨ (modulus ≠ (-1))) ” &&
  “ (modulus ≠ (0 : Int)) ”

noncomputable def modular_mul_safety_wit_32 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> ((Z.quot b_2 2)))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> (res))
|--
  “ ((a_2 + a_2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (a_2 + a_2)) ”

noncomputable def modular_mul_safety_wit_33 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> ((Z.quot b_2 2)))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> (res))
|--
  “ (((a_2 + a_2) ≠ (INT_MIN)) ∨ (modulus ≠ (-1))) ” &&
  “ (modulus ≠ (0 : Int)) ”

noncomputable def modular_mul_safety_wit_34 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> ((Z.quot b_2 2)))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> (res))
|--
  “ ((a_2 + a_2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (a_2 + a_2)) ”

noncomputable def modular_mul_safety_wit_35 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : (b_2 <= (0 : Int))) (PreH2 : ((0 : Int) < modulus)) (PreH3 : ((modulus * 2) <= INT_MAX)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 <= INT_MAX)) (PreH6 : (flag = 1)) (PreH7 : (((0 : Int) - modulus) < a_2)) (PreH8 : (a_2 < modulus)) (PreH9 : (((0 : Int) - modulus) < res)) (PreH10 : (res < modulus)) (PreH11 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> (res))
|--
  “ ((res * flag) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (res * flag)) ”

noncomputable def modular_mul_safety_wit_36 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : (b_2 <= (0 : Int))) (PreH2 : ((0 : Int) < modulus)) (PreH3 : ((modulus * 2) <= INT_MAX)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 <= INT_MAX)) (PreH6 : (flag = ((0 : Int) - 1))) (PreH7 : (((0 : Int) - modulus) < a_2)) (PreH8 : (a_2 < modulus)) (PreH9 : (((0 : Int) - modulus) < res)) (PreH10 : (res < modulus)) (PreH11 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> (res))
|--
  “ ((res * flag) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (res * flag)) ”

noncomputable def modular_mul_entail_wit_1_1 : Prop :=
  (
forall (a : Int) (b : Int) (modulus : Int) ,
forall (PreH1 : (b < (0 : Int))) (PreH2 : (((0 : Int) - modulus) < a)) (PreH3 : (a < modulus)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : ((0 : Int) < modulus)) (PreH7 : ((modulus * 2) <= INT_MAX)) ,
  TT && emp 
|--
  “ ((0 : Int) < modulus) ” &&
  “ ((modulus * 2) <= INT_MAX) ” &&
  “ ((0 : Int) <= (-b)) ” &&
  “ ((-b) <= INT_MAX) ” &&
  “ ((-1) = ((0 : Int) - 1)) ” &&
  “ (((0 : Int) - modulus) < a) ” &&
  “ (a < modulus) ” &&
  “ (((0 : Int) - modulus) < (0 : Int)) ” &&
  “ ((0 : Int) < modulus) ” &&
  “ (ModularMulProgress a b modulus a (-b) (0 : Int) (-1)) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (modulus : Int) ,
forall (PreH1 : (b < (0 : Int))) (PreH2 : (((0 : Int) - modulus) < a)) (PreH3 : (a < modulus)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : ((0 : Int) < modulus)) (PreH7 : ((modulus * 2) <= INT_MAX)) ,
  TT && emp 
|--
  “ (ModularMulProgress a b modulus a (-b) (0 : Int) (-1)) ”
  &&  emp
)

noncomputable def modular_mul_entail_wit_1_1_split_goal_1 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) ,
forall (PreH1 : (b < (0 : Int))) (PreH2 : (((0 : Int) - modulus) < a)) (PreH3 : (a < modulus)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : ((0 : Int) < modulus)) (PreH7 : ((modulus * 2) <= INT_MAX)) ,
  (ModularMulProgress a b modulus a (-b) (0 : Int) (-1))

noncomputable def modular_mul_entail_wit_1_2 : Prop :=
  (
forall (a : Int) (b : Int) (modulus : Int) ,
forall (PreH1 : (b >= (0 : Int))) (PreH2 : (((0 : Int) - modulus) < a)) (PreH3 : (a < modulus)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : ((0 : Int) < modulus)) (PreH7 : ((modulus * 2) <= INT_MAX)) ,
  TT && emp 
|--
  “ ((0 : Int) < modulus) ” &&
  “ ((modulus * 2) <= INT_MAX) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= INT_MAX) ” &&
  “ (1 = 1) ” &&
  “ (((0 : Int) - modulus) < a) ” &&
  “ (a < modulus) ” &&
  “ (((0 : Int) - modulus) < (0 : Int)) ” &&
  “ ((0 : Int) < modulus) ” &&
  “ (ModularMulProgress a b modulus a b (0 : Int) 1) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (modulus : Int) ,
forall (PreH1 : (b >= (0 : Int))) (PreH2 : (((0 : Int) - modulus) < a)) (PreH3 : (a < modulus)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : ((0 : Int) < modulus)) (PreH7 : ((modulus * 2) <= INT_MAX)) ,
  TT && emp 
|--
  “ (ModularMulProgress a b modulus a b (0 : Int) 1) ”
  &&  emp
)

noncomputable def modular_mul_entail_wit_1_2_split_goal_1 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) ,
forall (PreH1 : (b >= (0 : Int))) (PreH2 : (((0 : Int) - modulus) < a)) (PreH3 : (a < modulus)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : ((0 : Int) < modulus)) (PreH7 : ((modulus * 2) <= INT_MAX)) ,
  (ModularMulProgress a b modulus a b (0 : Int) 1)

noncomputable def modular_mul_entail_wit_2_1 : Prop :=
  (
forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  TT && emp 
|--
  “ ((0 : Int) < modulus) ” &&
  “ ((modulus * 2) <= INT_MAX) ” &&
  “ ((0 : Int) <= (Z.quot b_2 2)) ” &&
  “ ((Z.quot b_2 2) <= INT_MAX) ” &&
  “ (flag = ((0 : Int) - 1)) ” &&
  “ (((0 : Int) - modulus) < (Z.rem (a_2 + a_2) modulus)) ” &&
  “ ((Z.rem (a_2 + a_2) modulus) < modulus) ” &&
  “ (((0 : Int) - modulus) < (Z.rem (res + a_2) modulus)) ” &&
  “ ((Z.rem (res + a_2) modulus) < modulus) ” &&
  “ (ModularMulProgress a b modulus (Z.rem (a_2 + a_2) modulus) (Z.quot b_2 2) (Z.rem (res + a_2) modulus) flag) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  TT && emp 
|--
  “ (ModularMulProgress a b modulus (Z.rem (a_2 + a_2) modulus) (Z.quot b_2 2) (Z.rem (res + a_2) modulus) ((0 : Int) - 1)) ” &&
  “ ((Z.rem (res + a_2) modulus) < modulus) ” &&
  “ (((0 : Int) - modulus) < (Z.rem (res + a_2) modulus)) ” &&
  “ ((Z.rem (a_2 + a_2) modulus) < modulus) ” &&
  “ (((0 : Int) - modulus) < (Z.rem (a_2 + a_2) modulus)) ” &&
  “ ((Z.quot b_2 2) <= INT_MAX) ” &&
  “ ((0 : Int) <= (Z.quot b_2 2)) ”
  &&  emp
)

noncomputable def modular_mul_entail_wit_2_1_split_goal_1 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  (ModularMulProgress a b modulus (Z.rem (a_2 + a_2) modulus) (Z.quot b_2 2) (Z.rem (res + a_2) modulus) ((0 : Int) - 1))

noncomputable def modular_mul_entail_wit_2_1_split_goal_2 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((Z.rem (res + a_2) modulus) < modulus)

noncomputable def modular_mul_entail_wit_2_1_split_goal_3 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  (((0 : Int) - modulus) < (Z.rem (res + a_2) modulus))

noncomputable def modular_mul_entail_wit_2_1_split_goal_4 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((Z.rem (a_2 + a_2) modulus) < modulus)

noncomputable def modular_mul_entail_wit_2_1_split_goal_5 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  (((0 : Int) - modulus) < (Z.rem (a_2 + a_2) modulus))

noncomputable def modular_mul_entail_wit_2_1_split_goal_6 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((Z.quot b_2 2) <= INT_MAX)

noncomputable def modular_mul_entail_wit_2_1_split_goal_7 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((0 : Int) <= (Z.quot b_2 2))

noncomputable def modular_mul_entail_wit_2_2 : Prop :=
  (
forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  TT && emp 
|--
  “ ((0 : Int) < modulus) ” &&
  “ ((modulus * 2) <= INT_MAX) ” &&
  “ ((0 : Int) <= (Z.quot b_2 2)) ” &&
  “ ((Z.quot b_2 2) <= INT_MAX) ” &&
  “ (flag = 1) ” &&
  “ (((0 : Int) - modulus) < (Z.rem (a_2 + a_2) modulus)) ” &&
  “ ((Z.rem (a_2 + a_2) modulus) < modulus) ” &&
  “ (((0 : Int) - modulus) < (Z.rem (res + a_2) modulus)) ” &&
  “ ((Z.rem (res + a_2) modulus) < modulus) ” &&
  “ (ModularMulProgress a b modulus (Z.rem (a_2 + a_2) modulus) (Z.quot b_2 2) (Z.rem (res + a_2) modulus) flag) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  TT && emp 
|--
  “ (ModularMulProgress a b modulus (Z.rem (a_2 + a_2) modulus) (Z.quot b_2 2) (Z.rem (res + a_2) modulus) 1) ” &&
  “ ((Z.rem (res + a_2) modulus) < modulus) ” &&
  “ (((0 : Int) - modulus) < (Z.rem (res + a_2) modulus)) ” &&
  “ ((Z.rem (a_2 + a_2) modulus) < modulus) ” &&
  “ (((0 : Int) - modulus) < (Z.rem (a_2 + a_2) modulus)) ” &&
  “ ((Z.quot b_2 2) <= INT_MAX) ” &&
  “ ((0 : Int) <= (Z.quot b_2 2)) ”
  &&  emp
)

noncomputable def modular_mul_entail_wit_2_2_split_goal_1 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  (ModularMulProgress a b modulus (Z.rem (a_2 + a_2) modulus) (Z.quot b_2 2) (Z.rem (res + a_2) modulus) 1)

noncomputable def modular_mul_entail_wit_2_2_split_goal_2 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((Z.rem (res + a_2) modulus) < modulus)

noncomputable def modular_mul_entail_wit_2_2_split_goal_3 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  (((0 : Int) - modulus) < (Z.rem (res + a_2) modulus))

noncomputable def modular_mul_entail_wit_2_2_split_goal_4 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((Z.rem (a_2 + a_2) modulus) < modulus)

noncomputable def modular_mul_entail_wit_2_2_split_goal_5 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  (((0 : Int) - modulus) < (Z.rem (a_2 + a_2) modulus))

noncomputable def modular_mul_entail_wit_2_2_split_goal_6 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((Z.quot b_2 2) <= INT_MAX)

noncomputable def modular_mul_entail_wit_2_2_split_goal_7 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((0 : Int) <= (Z.quot b_2 2))

noncomputable def modular_mul_entail_wit_2_3 : Prop :=
  (
forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  TT && emp 
|--
  “ ((0 : Int) < modulus) ” &&
  “ ((modulus * 2) <= INT_MAX) ” &&
  “ ((0 : Int) <= (Z.quot b_2 2)) ” &&
  “ ((Z.quot b_2 2) <= INT_MAX) ” &&
  “ (flag = ((0 : Int) - 1)) ” &&
  “ (((0 : Int) - modulus) < (Z.rem (a_2 + a_2) modulus)) ” &&
  “ ((Z.rem (a_2 + a_2) modulus) < modulus) ” &&
  “ (((0 : Int) - modulus) < res) ” &&
  “ (res < modulus) ” &&
  “ (ModularMulProgress a b modulus (Z.rem (a_2 + a_2) modulus) (Z.quot b_2 2) res flag) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  TT && emp 
|--
  “ (ModularMulProgress a b modulus (Z.rem (a_2 + a_2) modulus) (Z.quot b_2 2) res ((0 : Int) - 1)) ” &&
  “ ((Z.rem (a_2 + a_2) modulus) < modulus) ” &&
  “ (((0 : Int) - modulus) < (Z.rem (a_2 + a_2) modulus)) ” &&
  “ ((Z.quot b_2 2) <= INT_MAX) ” &&
  “ ((0 : Int) <= (Z.quot b_2 2)) ”
  &&  emp
)

noncomputable def modular_mul_entail_wit_2_3_split_goal_1 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  (ModularMulProgress a b modulus (Z.rem (a_2 + a_2) modulus) (Z.quot b_2 2) res ((0 : Int) - 1))

noncomputable def modular_mul_entail_wit_2_3_split_goal_2 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((Z.rem (a_2 + a_2) modulus) < modulus)

noncomputable def modular_mul_entail_wit_2_3_split_goal_3 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  (((0 : Int) - modulus) < (Z.rem (a_2 + a_2) modulus))

noncomputable def modular_mul_entail_wit_2_3_split_goal_4 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((Z.quot b_2 2) <= INT_MAX)

noncomputable def modular_mul_entail_wit_2_3_split_goal_5 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((0 : Int) <= (Z.quot b_2 2))

noncomputable def modular_mul_entail_wit_2_4 : Prop :=
  (
forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  TT && emp 
|--
  “ ((0 : Int) < modulus) ” &&
  “ ((modulus * 2) <= INT_MAX) ” &&
  “ ((0 : Int) <= (Z.quot b_2 2)) ” &&
  “ ((Z.quot b_2 2) <= INT_MAX) ” &&
  “ (flag = 1) ” &&
  “ (((0 : Int) - modulus) < (Z.rem (a_2 + a_2) modulus)) ” &&
  “ ((Z.rem (a_2 + a_2) modulus) < modulus) ” &&
  “ (((0 : Int) - modulus) < res) ” &&
  “ (res < modulus) ” &&
  “ (ModularMulProgress a b modulus (Z.rem (a_2 + a_2) modulus) (Z.quot b_2 2) res flag) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  TT && emp 
|--
  “ (ModularMulProgress a b modulus (Z.rem (a_2 + a_2) modulus) (Z.quot b_2 2) res 1) ” &&
  “ ((Z.rem (a_2 + a_2) modulus) < modulus) ” &&
  “ (((0 : Int) - modulus) < (Z.rem (a_2 + a_2) modulus)) ” &&
  “ ((Z.quot b_2 2) <= INT_MAX) ” &&
  “ ((0 : Int) <= (Z.quot b_2 2)) ”
  &&  emp
)

noncomputable def modular_mul_entail_wit_2_4_split_goal_1 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  (ModularMulProgress a b modulus (Z.rem (a_2 + a_2) modulus) (Z.quot b_2 2) res 1)

noncomputable def modular_mul_entail_wit_2_4_split_goal_2 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((Z.rem (a_2 + a_2) modulus) < modulus)

noncomputable def modular_mul_entail_wit_2_4_split_goal_3 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  (((0 : Int) - modulus) < (Z.rem (a_2 + a_2) modulus))

noncomputable def modular_mul_entail_wit_2_4_split_goal_4 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((Z.quot b_2 2) <= INT_MAX)

noncomputable def modular_mul_entail_wit_2_4_split_goal_5 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((0 : Int) <= (Z.quot b_2 2))

noncomputable def modular_mul_return_wit_1 : Prop :=
  (
forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : (b_2 <= (0 : Int))) (PreH2 : ((0 : Int) < modulus)) (PreH3 : ((modulus * 2) <= INT_MAX)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 <= INT_MAX)) (PreH6 : (flag = ((0 : Int) - 1))) (PreH7 : (((0 : Int) - modulus) < a_2)) (PreH8 : (a_2 < modulus)) (PreH9 : (((0 : Int) - modulus) < res)) (PreH10 : (res < modulus)) (PreH11 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  TT && emp 
|--
  “ (ModularMul a b modulus (res * flag)) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : (b_2 <= (0 : Int))) (PreH2 : ((0 : Int) < modulus)) (PreH3 : ((modulus * 2) <= INT_MAX)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 <= INT_MAX)) (PreH6 : (flag = ((0 : Int) - 1))) (PreH7 : (((0 : Int) - modulus) < a_2)) (PreH8 : (a_2 < modulus)) (PreH9 : (((0 : Int) - modulus) < res)) (PreH10 : (res < modulus)) (PreH11 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  TT && emp 
|--
  “ (ModularMul a b modulus (res * ((0 : Int) - 1))) ”
  &&  emp
)

noncomputable def modular_mul_return_wit_1_split_goal_1 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : (b_2 <= (0 : Int))) (PreH2 : ((0 : Int) < modulus)) (PreH3 : ((modulus * 2) <= INT_MAX)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 <= INT_MAX)) (PreH6 : (flag = ((0 : Int) - 1))) (PreH7 : (((0 : Int) - modulus) < a_2)) (PreH8 : (a_2 < modulus)) (PreH9 : (((0 : Int) - modulus) < res)) (PreH10 : (res < modulus)) (PreH11 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  (ModularMul a b modulus (res * ((0 : Int) - 1)))

noncomputable def modular_mul_return_wit_2 : Prop :=
  (
forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : (b_2 <= (0 : Int))) (PreH2 : ((0 : Int) < modulus)) (PreH3 : ((modulus * 2) <= INT_MAX)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 <= INT_MAX)) (PreH6 : (flag = 1)) (PreH7 : (((0 : Int) - modulus) < a_2)) (PreH8 : (a_2 < modulus)) (PreH9 : (((0 : Int) - modulus) < res)) (PreH10 : (res < modulus)) (PreH11 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  TT && emp 
|--
  “ (ModularMul a b modulus (res * flag)) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : (b_2 <= (0 : Int))) (PreH2 : ((0 : Int) < modulus)) (PreH3 : ((modulus * 2) <= INT_MAX)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 <= INT_MAX)) (PreH6 : (flag = 1)) (PreH7 : (((0 : Int) - modulus) < a_2)) (PreH8 : (a_2 < modulus)) (PreH9 : (((0 : Int) - modulus) < res)) (PreH10 : (res < modulus)) (PreH11 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  TT && emp 
|--
  “ (ModularMul a b modulus (res * 1)) ”
  &&  emp
)

noncomputable def modular_mul_return_wit_2_split_goal_1 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : (b_2 <= (0 : Int))) (PreH2 : ((0 : Int) < modulus)) (PreH3 : ((modulus * 2) <= INT_MAX)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 <= INT_MAX)) (PreH6 : (flag = 1)) (PreH7 : (((0 : Int) - modulus) < a_2)) (PreH8 : (a_2 < modulus)) (PreH9 : (((0 : Int) - modulus) < res)) (PreH10 : (res < modulus)) (PreH11 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  (ModularMul a b modulus (res * 1))


structure VC_Correct : Type where
  proof_of_modular_mul_safety_wit_1 : modular_mul_safety_wit_1
  proof_of_modular_mul_safety_wit_2 : modular_mul_safety_wit_2
  proof_of_modular_mul_safety_wit_3 : modular_mul_safety_wit_3
  proof_of_modular_mul_safety_wit_4 : modular_mul_safety_wit_4
  proof_of_modular_mul_safety_wit_5 : modular_mul_safety_wit_5
  proof_of_modular_mul_safety_wit_6 : modular_mul_safety_wit_6
  proof_of_modular_mul_safety_wit_7 : modular_mul_safety_wit_7
  proof_of_modular_mul_safety_wit_8 : modular_mul_safety_wit_8
  proof_of_modular_mul_safety_wit_9 : modular_mul_safety_wit_9
  proof_of_modular_mul_safety_wit_10 : modular_mul_safety_wit_10
  proof_of_modular_mul_safety_wit_11 : modular_mul_safety_wit_11
  proof_of_modular_mul_safety_wit_12 : modular_mul_safety_wit_12
  proof_of_modular_mul_safety_wit_13 : modular_mul_safety_wit_13
  proof_of_modular_mul_safety_wit_14 : modular_mul_safety_wit_14
  proof_of_modular_mul_safety_wit_15 : modular_mul_safety_wit_15
  proof_of_modular_mul_safety_wit_16 : modular_mul_safety_wit_16
  proof_of_modular_mul_safety_wit_17 : modular_mul_safety_wit_17
  proof_of_modular_mul_safety_wit_18 : modular_mul_safety_wit_18
  proof_of_modular_mul_safety_wit_19 : modular_mul_safety_wit_19
  proof_of_modular_mul_safety_wit_20 : modular_mul_safety_wit_20
  proof_of_modular_mul_safety_wit_21 : modular_mul_safety_wit_21
  proof_of_modular_mul_safety_wit_22 : modular_mul_safety_wit_22
  proof_of_modular_mul_safety_wit_23 : modular_mul_safety_wit_23
  proof_of_modular_mul_safety_wit_24 : modular_mul_safety_wit_24
  proof_of_modular_mul_safety_wit_25 : modular_mul_safety_wit_25
  proof_of_modular_mul_safety_wit_26 : modular_mul_safety_wit_26
  proof_of_modular_mul_safety_wit_27 : modular_mul_safety_wit_27
  proof_of_modular_mul_safety_wit_28 : modular_mul_safety_wit_28
  proof_of_modular_mul_safety_wit_29 : modular_mul_safety_wit_29
  proof_of_modular_mul_safety_wit_30 : modular_mul_safety_wit_30
  proof_of_modular_mul_safety_wit_31 : modular_mul_safety_wit_31
  proof_of_modular_mul_safety_wit_32 : modular_mul_safety_wit_32
  proof_of_modular_mul_safety_wit_33 : modular_mul_safety_wit_33
  proof_of_modular_mul_safety_wit_34 : modular_mul_safety_wit_34
  proof_of_modular_mul_safety_wit_35 : modular_mul_safety_wit_35
  proof_of_modular_mul_safety_wit_36 : modular_mul_safety_wit_36
  proof_of_modular_mul_entail_wit_1_1 : modular_mul_entail_wit_1_1
  proof_of_modular_mul_entail_wit_1_2 : modular_mul_entail_wit_1_2
  proof_of_modular_mul_entail_wit_2_1 : modular_mul_entail_wit_2_1
  proof_of_modular_mul_entail_wit_2_2 : modular_mul_entail_wit_2_2
  proof_of_modular_mul_entail_wit_2_3 : modular_mul_entail_wit_2_3
  proof_of_modular_mul_entail_wit_2_4 : modular_mul_entail_wit_2_4
  proof_of_modular_mul_return_wit_1 : modular_mul_return_wit_1
  proof_of_modular_mul_return_wit_2 : modular_mul_return_wit_2

end SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_goal
