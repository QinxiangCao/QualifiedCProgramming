import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Algorithms.modular_power.modular_power_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.modular_power.modular_power_goal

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

noncomputable def modular_power_safety_wit_1 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a < modulus)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (2 <= modulus)) (PreH5 : (modulus <= 100000)) ,
  ((( &( "result" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "modulus" ) )) # Int |-> (modulus))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def modular_power_safety_wit_2 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (result : Int) ,
forall (PreH1 : (2 <= modulus)) (PreH2 : (modulus <= 100000)) (PreH3 : ((0 : Int) <= a_2)) (PreH4 : (a_2 < modulus)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : ((0 : Int) <= result)) (PreH7 : (result < modulus)) (PreH8 : (ModularPowerProgress a b modulus a_2 b_2 result)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def modular_power_safety_wit_3 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (result : Int) ,
forall (PreH1 : (b_2 > (0 : Int))) (PreH2 : (2 <= modulus)) (PreH3 : (modulus <= 100000)) (PreH4 : ((0 : Int) <= a_2)) (PreH5 : (a_2 < modulus)) (PreH6 : ((0 : Int) <= b_2)) (PreH7 : ((0 : Int) <= result)) (PreH8 : (result < modulus)) (PreH9 : (ModularPowerProgress a b modulus a_2 b_2 result)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ ((b_2 ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def modular_power_safety_wit_4 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (result : Int) ,
forall (PreH1 : (b_2 > (0 : Int))) (PreH2 : (2 <= modulus)) (PreH3 : (modulus <= 100000)) (PreH4 : ((0 : Int) <= a_2)) (PreH5 : (a_2 < modulus)) (PreH6 : ((0 : Int) <= b_2)) (PreH7 : ((0 : Int) <= result)) (PreH8 : (result < modulus)) (PreH9 : (ModularPowerProgress a b modulus a_2 b_2 result)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def modular_power_safety_wit_5 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (result : Int) ,
forall (PreH1 : (b_2 > (0 : Int))) (PreH2 : (2 <= modulus)) (PreH3 : (modulus <= 100000)) (PreH4 : ((0 : Int) <= a_2)) (PreH5 : (a_2 < modulus)) (PreH6 : ((0 : Int) <= b_2)) (PreH7 : ((0 : Int) <= result)) (PreH8 : (result < modulus)) (PreH9 : (ModularPowerProgress a b modulus a_2 b_2 result)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def modular_power_safety_wit_6 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (result : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 100000)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < modulus)) (PreH7 : ((0 : Int) <= b_2)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < modulus)) (PreH10 : (ModularPowerProgress a b modulus a_2 b_2 result)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ (((result * a_2) ≠ (-9223372036854775808)) ∨ (modulus ≠ (-1))) ” &&
  “ (modulus ≠ (0 : Int)) ”

noncomputable def modular_power_safety_wit_7 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (result : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 100000)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < modulus)) (PreH7 : ((0 : Int) <= b_2)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < modulus)) (PreH10 : (ModularPowerProgress a b modulus a_2 b_2 result)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ ((result * a_2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (result * a_2)) ”

noncomputable def modular_power_safety_wit_8 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (result : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 100000)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < modulus)) (PreH7 : ((0 : Int) <= b_2)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < modulus)) (PreH10 : (ModularPowerProgress a b modulus a_2 b_2 result)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "result" ) )) # Int |-> ((signed_last_nbits ((Z.rem (result * a_2) modulus)) (32))))
|--
  “ (((a_2 * a_2) ≠ (-9223372036854775808)) ∨ (modulus ≠ (-1))) ” &&
  “ (modulus ≠ (0 : Int)) ”

noncomputable def modular_power_safety_wit_9 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (result : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 100000)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < modulus)) (PreH7 : ((0 : Int) <= b_2)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < modulus)) (PreH10 : (ModularPowerProgress a b modulus a_2 b_2 result)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "result" ) )) # Int |-> ((signed_last_nbits ((Z.rem (result * a_2) modulus)) (32))))
|--
  “ ((a_2 * a_2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (a_2 * a_2)) ”

noncomputable def modular_power_safety_wit_10 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (result : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 100000)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < modulus)) (PreH7 : ((0 : Int) <= b_2)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < modulus)) (PreH10 : (ModularPowerProgress a b modulus a_2 b_2 result)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ (((a_2 * a_2) ≠ (-9223372036854775808)) ∨ (modulus ≠ (-1))) ” &&
  “ (modulus ≠ (0 : Int)) ”

noncomputable def modular_power_safety_wit_11 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (result : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 100000)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < modulus)) (PreH7 : ((0 : Int) <= b_2)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < modulus)) (PreH10 : (ModularPowerProgress a b modulus a_2 b_2 result)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ ((a_2 * a_2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (a_2 * a_2)) ”

noncomputable def modular_power_safety_wit_12 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (result : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 100000)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < modulus)) (PreH7 : ((0 : Int) <= b_2)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < modulus)) (PreH10 : (ModularPowerProgress a b modulus a_2 b_2 result)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "a" ) )) # Int |-> ((signed_last_nbits ((Z.rem (a_2 * a_2) modulus)) (32))))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "result" ) )) # Int |-> ((signed_last_nbits ((Z.rem (result * a_2) modulus)) (32))))
|--
  “ ((b_2 ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def modular_power_safety_wit_13 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (result : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 100000)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < modulus)) (PreH7 : ((0 : Int) <= b_2)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < modulus)) (PreH10 : (ModularPowerProgress a b modulus a_2 b_2 result)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "a" ) )) # Int |-> ((signed_last_nbits ((Z.rem (a_2 * a_2) modulus)) (32))))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "result" ) )) # Int |-> ((signed_last_nbits ((Z.rem (result * a_2) modulus)) (32))))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def modular_power_safety_wit_14 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (result : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 100000)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < modulus)) (PreH7 : ((0 : Int) <= b_2)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < modulus)) (PreH10 : (ModularPowerProgress a b modulus a_2 b_2 result)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "a" ) )) # Int |-> ((signed_last_nbits ((Z.rem (a_2 * a_2) modulus)) (32))))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ ((b_2 ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def modular_power_safety_wit_15 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (result : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 100000)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < modulus)) (PreH7 : ((0 : Int) <= b_2)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < modulus)) (PreH10 : (ModularPowerProgress a b modulus a_2 b_2 result)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "a" ) )) # Int |-> ((signed_last_nbits ((Z.rem (a_2 * a_2) modulus)) (32))))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def modular_power_entail_wit_1 : Prop :=
  (
forall (a : Int) (b : Int) (modulus : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a < modulus)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (2 <= modulus)) (PreH5 : (modulus <= 100000)) ,
  TT && emp 
|--
  “ (2 <= modulus) ” &&
  “ (modulus <= 100000) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (a < modulus) ” &&
  “ ((0 : Int) <= b) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (1 < modulus) ” &&
  “ (ModularPowerProgress a b modulus a b 1) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (modulus : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a < modulus)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (2 <= modulus)) (PreH5 : (modulus <= 100000)) ,
  TT && emp 
|--
  “ (ModularPowerProgress a b modulus a b 1) ”
  &&  emp
)

noncomputable def modular_power_entail_wit_1_split_goal_1 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a < modulus)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (2 <= modulus)) (PreH5 : (modulus <= 100000)) ,
  (ModularPowerProgress a b modulus a b 1)

noncomputable def modular_power_entail_wit_2_1 : Prop :=
  (
forall (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (result : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 100000)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < modulus)) (PreH7 : ((0 : Int) <= b_2)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < modulus)) (PreH10 : (ModularPowerProgress a b modulus a_2 b_2 result)) ,
  TT && emp 
|--
  “ (2 <= modulus) ” &&
  “ (modulus <= 100000) ” &&
  “ ((0 : Int) <= (signed_last_nbits ((Z.rem (a_2 * a_2) modulus)) (32))) ” &&
  “ ((signed_last_nbits ((Z.rem (a_2 * a_2) modulus)) (32)) < modulus) ” &&
  “ ((0 : Int) <= (Z.quot b_2 2)) ” &&
  “ ((0 : Int) <= (signed_last_nbits ((Z.rem (result * a_2) modulus)) (32))) ” &&
  “ ((signed_last_nbits ((Z.rem (result * a_2) modulus)) (32)) < modulus) ” &&
  “ (ModularPowerProgress a b modulus (signed_last_nbits ((Z.rem (a_2 * a_2) modulus)) (32)) (Z.quot b_2 2) (signed_last_nbits ((Z.rem (result * a_2) modulus)) (32))) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (result : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 100000)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < modulus)) (PreH7 : ((0 : Int) <= b_2)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < modulus)) (PreH10 : (ModularPowerProgress a b modulus a_2 b_2 result)) ,
  TT && emp 
|--
  “ (ModularPowerProgress a b modulus (signed_last_nbits ((Z.rem (a_2 * a_2) modulus)) (32)) (Z.quot b_2 2) (signed_last_nbits ((Z.rem (result * a_2) modulus)) (32))) ” &&
  “ ((signed_last_nbits ((Z.rem (result * a_2) modulus)) (32)) < modulus) ” &&
  “ ((0 : Int) <= (signed_last_nbits ((Z.rem (result * a_2) modulus)) (32))) ” &&
  “ ((0 : Int) <= (Z.quot b_2 2)) ” &&
  “ ((signed_last_nbits ((Z.rem (a_2 * a_2) modulus)) (32)) < modulus) ” &&
  “ ((0 : Int) <= (signed_last_nbits ((Z.rem (a_2 * a_2) modulus)) (32))) ”
  &&  emp
)

noncomputable def modular_power_entail_wit_2_1_split_goal_1 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (result : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 100000)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < modulus)) (PreH7 : ((0 : Int) <= b_2)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < modulus)) (PreH10 : (ModularPowerProgress a b modulus a_2 b_2 result)) ,
  (ModularPowerProgress a b modulus (signed_last_nbits ((Z.rem (a_2 * a_2) modulus)) (32)) (Z.quot b_2 2) (signed_last_nbits ((Z.rem (result * a_2) modulus)) (32)))

noncomputable def modular_power_entail_wit_2_1_split_goal_2 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (result : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 100000)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < modulus)) (PreH7 : ((0 : Int) <= b_2)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < modulus)) (PreH10 : (ModularPowerProgress a b modulus a_2 b_2 result)) ,
  ((signed_last_nbits ((Z.rem (result * a_2) modulus)) (32)) < modulus)

noncomputable def modular_power_entail_wit_2_1_split_goal_3 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (result : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 100000)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < modulus)) (PreH7 : ((0 : Int) <= b_2)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < modulus)) (PreH10 : (ModularPowerProgress a b modulus a_2 b_2 result)) ,
  ((0 : Int) <= (signed_last_nbits ((Z.rem (result * a_2) modulus)) (32)))

noncomputable def modular_power_entail_wit_2_1_split_goal_4 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (result : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 100000)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < modulus)) (PreH7 : ((0 : Int) <= b_2)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < modulus)) (PreH10 : (ModularPowerProgress a b modulus a_2 b_2 result)) ,
  ((0 : Int) <= (Z.quot b_2 2))

noncomputable def modular_power_entail_wit_2_1_split_goal_5 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (result : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 100000)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < modulus)) (PreH7 : ((0 : Int) <= b_2)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < modulus)) (PreH10 : (ModularPowerProgress a b modulus a_2 b_2 result)) ,
  ((signed_last_nbits ((Z.rem (a_2 * a_2) modulus)) (32)) < modulus)

noncomputable def modular_power_entail_wit_2_1_split_goal_6 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (result : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 100000)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < modulus)) (PreH7 : ((0 : Int) <= b_2)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < modulus)) (PreH10 : (ModularPowerProgress a b modulus a_2 b_2 result)) ,
  ((0 : Int) <= (signed_last_nbits ((Z.rem (a_2 * a_2) modulus)) (32)))

noncomputable def modular_power_entail_wit_2_2 : Prop :=
  (
forall (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (result : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 100000)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < modulus)) (PreH7 : ((0 : Int) <= b_2)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < modulus)) (PreH10 : (ModularPowerProgress a b modulus a_2 b_2 result)) ,
  TT && emp 
|--
  “ (2 <= modulus) ” &&
  “ (modulus <= 100000) ” &&
  “ ((0 : Int) <= (signed_last_nbits ((Z.rem (a_2 * a_2) modulus)) (32))) ” &&
  “ ((signed_last_nbits ((Z.rem (a_2 * a_2) modulus)) (32)) < modulus) ” &&
  “ ((0 : Int) <= (Z.quot b_2 2)) ” &&
  “ ((0 : Int) <= result) ” &&
  “ (result < modulus) ” &&
  “ (ModularPowerProgress a b modulus (signed_last_nbits ((Z.rem (a_2 * a_2) modulus)) (32)) (Z.quot b_2 2) result) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (result : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 100000)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < modulus)) (PreH7 : ((0 : Int) <= b_2)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < modulus)) (PreH10 : (ModularPowerProgress a b modulus a_2 b_2 result)) ,
  TT && emp 
|--
  “ (ModularPowerProgress a b modulus (signed_last_nbits ((Z.rem (a_2 * a_2) modulus)) (32)) (Z.quot b_2 2) result) ” &&
  “ ((0 : Int) <= (Z.quot b_2 2)) ” &&
  “ ((signed_last_nbits ((Z.rem (a_2 * a_2) modulus)) (32)) < modulus) ” &&
  “ ((0 : Int) <= (signed_last_nbits ((Z.rem (a_2 * a_2) modulus)) (32))) ”
  &&  emp
)

noncomputable def modular_power_entail_wit_2_2_split_goal_1 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (result : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 100000)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < modulus)) (PreH7 : ((0 : Int) <= b_2)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < modulus)) (PreH10 : (ModularPowerProgress a b modulus a_2 b_2 result)) ,
  (ModularPowerProgress a b modulus (signed_last_nbits ((Z.rem (a_2 * a_2) modulus)) (32)) (Z.quot b_2 2) result)

noncomputable def modular_power_entail_wit_2_2_split_goal_2 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (result : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 100000)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < modulus)) (PreH7 : ((0 : Int) <= b_2)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < modulus)) (PreH10 : (ModularPowerProgress a b modulus a_2 b_2 result)) ,
  ((0 : Int) <= (Z.quot b_2 2))

noncomputable def modular_power_entail_wit_2_2_split_goal_3 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (result : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 100000)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < modulus)) (PreH7 : ((0 : Int) <= b_2)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < modulus)) (PreH10 : (ModularPowerProgress a b modulus a_2 b_2 result)) ,
  ((signed_last_nbits ((Z.rem (a_2 * a_2) modulus)) (32)) < modulus)

noncomputable def modular_power_entail_wit_2_2_split_goal_4 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (result : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 100000)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < modulus)) (PreH7 : ((0 : Int) <= b_2)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < modulus)) (PreH10 : (ModularPowerProgress a b modulus a_2 b_2 result)) ,
  ((0 : Int) <= (signed_last_nbits ((Z.rem (a_2 * a_2) modulus)) (32)))

noncomputable def modular_power_return_wit_1 : Prop :=
  (
forall (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (result : Int) ,
forall (PreH1 : (b_2 <= (0 : Int))) (PreH2 : (2 <= modulus)) (PreH3 : (modulus <= 100000)) (PreH4 : ((0 : Int) <= a_2)) (PreH5 : (a_2 < modulus)) (PreH6 : ((0 : Int) <= b_2)) (PreH7 : ((0 : Int) <= result)) (PreH8 : (result < modulus)) (PreH9 : (ModularPowerProgress a b modulus a_2 b_2 result)) ,
  TT && emp 
|--
  “ (ModularPower a b modulus result) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (result : Int) ,
forall (PreH1 : (b_2 <= (0 : Int))) (PreH2 : (2 <= modulus)) (PreH3 : (modulus <= 100000)) (PreH4 : ((0 : Int) <= a_2)) (PreH5 : (a_2 < modulus)) (PreH6 : ((0 : Int) <= b_2)) (PreH7 : ((0 : Int) <= result)) (PreH8 : (result < modulus)) (PreH9 : (ModularPowerProgress a b modulus a_2 b_2 result)) ,
  TT && emp 
|--
  “ (ModularPower a b modulus result) ”
  &&  emp
)

noncomputable def modular_power_return_wit_1_split_goal_1 : Prop :=
  forall (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (result : Int) ,
forall (PreH1 : (b_2 <= (0 : Int))) (PreH2 : (2 <= modulus)) (PreH3 : (modulus <= 100000)) (PreH4 : ((0 : Int) <= a_2)) (PreH5 : (a_2 < modulus)) (PreH6 : ((0 : Int) <= b_2)) (PreH7 : ((0 : Int) <= result)) (PreH8 : (result < modulus)) (PreH9 : (ModularPowerProgress a b modulus a_2 b_2 result)) ,
  (ModularPower a b modulus result)


structure VC_Correct : Type where
  proof_of_modular_power_safety_wit_1 : modular_power_safety_wit_1
  proof_of_modular_power_safety_wit_2 : modular_power_safety_wit_2
  proof_of_modular_power_safety_wit_3 : modular_power_safety_wit_3
  proof_of_modular_power_safety_wit_4 : modular_power_safety_wit_4
  proof_of_modular_power_safety_wit_5 : modular_power_safety_wit_5
  proof_of_modular_power_safety_wit_6 : modular_power_safety_wit_6
  proof_of_modular_power_safety_wit_7 : modular_power_safety_wit_7
  proof_of_modular_power_safety_wit_8 : modular_power_safety_wit_8
  proof_of_modular_power_safety_wit_9 : modular_power_safety_wit_9
  proof_of_modular_power_safety_wit_10 : modular_power_safety_wit_10
  proof_of_modular_power_safety_wit_11 : modular_power_safety_wit_11
  proof_of_modular_power_safety_wit_12 : modular_power_safety_wit_12
  proof_of_modular_power_safety_wit_13 : modular_power_safety_wit_13
  proof_of_modular_power_safety_wit_14 : modular_power_safety_wit_14
  proof_of_modular_power_safety_wit_15 : modular_power_safety_wit_15
  proof_of_modular_power_entail_wit_1 : modular_power_entail_wit_1
  proof_of_modular_power_entail_wit_2_1 : modular_power_entail_wit_2_1
  proof_of_modular_power_entail_wit_2_2 : modular_power_entail_wit_2_2
  proof_of_modular_power_return_wit_1 : modular_power_return_wit_1

end SimpleC.EE.LLM_bench.Algorithms.modular_power.modular_power_goal
