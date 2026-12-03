import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P029_817A_treasure_hunt_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P029_817A_treasure_hunt_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P029_817A_treasure_hunt_lib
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

noncomputable def solver_safety_wit_1 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (x : Int) (y : Int) ,
forall (PreH1 : (x1 >= x2)) (PreH2 : ((-100000) <= x1)) (PreH3 : (x1 <= 100000)) (PreH4 : ((-100000) <= y1)) (PreH5 : (y1 <= 100000)) (PreH6 : ((-100000) <= x2)) (PreH7 : (x2 <= 100000)) (PreH8 : ((-100000) <= y2)) (PreH9 : (y2 <= 100000)) (PreH10 : (1 <= x)) (PreH11 : (x <= 100000)) (PreH12 : (1 <= y)) (PreH13 : (y <= 100000)) ,
  ((( &( "dy" ) )) # Int64 |->_)
  ** ((( &( "dx" ) )) # Int64 |->_)
  ** ((( &( "x1" ) )) # Int64 |-> (x1))
  ** ((( &( "y1" ) )) # Int64 |-> (y1))
  ** ((( &( "x2" ) )) # Int64 |-> (x2))
  ** ((( &( "y2" ) )) # Int64 |-> (y2))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "y" ) )) # Int64 |-> (y))
|--
  “ ((x1 - x2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (x1 - x2)) ”

noncomputable def solver_safety_wit_2 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (x : Int) (y : Int) ,
forall (PreH1 : (x1 < x2)) (PreH2 : ((-100000) <= x1)) (PreH3 : (x1 <= 100000)) (PreH4 : ((-100000) <= y1)) (PreH5 : (y1 <= 100000)) (PreH6 : ((-100000) <= x2)) (PreH7 : (x2 <= 100000)) (PreH8 : ((-100000) <= y2)) (PreH9 : (y2 <= 100000)) (PreH10 : (1 <= x)) (PreH11 : (x <= 100000)) (PreH12 : (1 <= y)) (PreH13 : (y <= 100000)) ,
  ((( &( "dy" ) )) # Int64 |->_)
  ** ((( &( "dx" ) )) # Int64 |->_)
  ** ((( &( "x1" ) )) # Int64 |-> (x1))
  ** ((( &( "y1" ) )) # Int64 |-> (y1))
  ** ((( &( "x2" ) )) # Int64 |-> (x2))
  ** ((( &( "y2" ) )) # Int64 |-> (y2))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "y" ) )) # Int64 |-> (y))
|--
  “ ((x2 - x1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (x2 - x1)) ”

noncomputable def solver_safety_wit_3 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (x : Int) (y : Int) ,
forall (PreH1 : (y1 >= y2)) (PreH2 : ((AbsDiff (x1) (x2)) = (AbsDiff (x1) (x2)))) (PreH3 : ((-100000) <= x1)) (PreH4 : (x1 <= 100000)) (PreH5 : ((-100000) <= y1)) (PreH6 : (y1 <= 100000)) (PreH7 : ((-100000) <= x2)) (PreH8 : (x2 <= 100000)) (PreH9 : ((-100000) <= y2)) (PreH10 : (y2 <= 100000)) (PreH11 : (1 <= x)) (PreH12 : (x <= 100000)) (PreH13 : (1 <= y)) (PreH14 : (y <= 100000)) ,
  ((( &( "dx" ) )) # Int64 |-> ((AbsDiff (x1) (x2))))
  ** ((( &( "x2" ) )) # Int64 |-> (x2))
  ** ((( &( "x1" ) )) # Int64 |-> (x1))
  ** ((( &( "dy" ) )) # Int64 |->_)
  ** ((( &( "y1" ) )) # Int64 |-> (y1))
  ** ((( &( "y2" ) )) # Int64 |-> (y2))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "y" ) )) # Int64 |-> (y))
|--
  “ ((y1 - y2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (y1 - y2)) ”

noncomputable def solver_safety_wit_4 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (x : Int) (y : Int) ,
forall (PreH1 : (y1 < y2)) (PreH2 : ((AbsDiff (x1) (x2)) = (AbsDiff (x1) (x2)))) (PreH3 : ((-100000) <= x1)) (PreH4 : (x1 <= 100000)) (PreH5 : ((-100000) <= y1)) (PreH6 : (y1 <= 100000)) (PreH7 : ((-100000) <= x2)) (PreH8 : (x2 <= 100000)) (PreH9 : ((-100000) <= y2)) (PreH10 : (y2 <= 100000)) (PreH11 : (1 <= x)) (PreH12 : (x <= 100000)) (PreH13 : (1 <= y)) (PreH14 : (y <= 100000)) ,
  ((( &( "dx" ) )) # Int64 |-> ((AbsDiff (x1) (x2))))
  ** ((( &( "x2" ) )) # Int64 |-> (x2))
  ** ((( &( "x1" ) )) # Int64 |-> (x1))
  ** ((( &( "dy" ) )) # Int64 |->_)
  ** ((( &( "y1" ) )) # Int64 |-> (y1))
  ** ((( &( "y2" ) )) # Int64 |-> (y2))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "y" ) )) # Int64 |-> (y))
|--
  “ ((y2 - y1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (y2 - y1)) ”

noncomputable def solver_safety_wit_5 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (x : Int) (y : Int) ,
forall (PreH1 : ((AbsDiff (y1) (y2)) = (AbsDiff (y1) (y2)))) (PreH2 : ((-100000) <= x1)) (PreH3 : (x1 <= 100000)) (PreH4 : ((-100000) <= y1)) (PreH5 : (y1 <= 100000)) (PreH6 : ((-100000) <= x2)) (PreH7 : (x2 <= 100000)) (PreH8 : ((-100000) <= y2)) (PreH9 : (y2 <= 100000)) (PreH10 : (1 <= x)) (PreH11 : (x <= 100000)) (PreH12 : (1 <= y)) (PreH13 : (y <= 100000)) ,
  ((( &( "dy" ) )) # Int64 |-> ((AbsDiff (y1) (y2))))
  ** ((( &( "y2" ) )) # Int64 |-> (y2))
  ** ((( &( "y1" ) )) # Int64 |-> (y1))
  ** ((( &( "dx" ) )) # Int64 |-> ((AbsDiff (x1) (x2))))
  ** ((( &( "x2" ) )) # Int64 |-> (x2))
  ** ((( &( "x1" ) )) # Int64 |-> (x1))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "y" ) )) # Int64 |-> (y))
|--
  “ (((AbsDiff (x1) (x2)) ≠ (-9223372036854775808)) ∨ (x ≠ (-1))) ” &&
  “ (x ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_6 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (x : Int) (y : Int) ,
forall (PreH1 : ((AbsDiff (y1) (y2)) = (AbsDiff (y1) (y2)))) (PreH2 : ((-100000) <= x1)) (PreH3 : (x1 <= 100000)) (PreH4 : ((-100000) <= y1)) (PreH5 : (y1 <= 100000)) (PreH6 : ((-100000) <= x2)) (PreH7 : (x2 <= 100000)) (PreH8 : ((-100000) <= y2)) (PreH9 : (y2 <= 100000)) (PreH10 : (1 <= x)) (PreH11 : (x <= 100000)) (PreH12 : (1 <= y)) (PreH13 : (y <= 100000)) ,
  ((( &( "dy" ) )) # Int64 |-> ((AbsDiff (y1) (y2))))
  ** ((( &( "y2" ) )) # Int64 |-> (y2))
  ** ((( &( "y1" ) )) # Int64 |-> (y1))
  ** ((( &( "dx" ) )) # Int64 |-> ((AbsDiff (x1) (x2))))
  ** ((( &( "x2" ) )) # Int64 |-> (x2))
  ** ((( &( "x1" ) )) # Int64 |-> (x1))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "y" ) )) # Int64 |-> (y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_7 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (x : Int) (y : Int) ,
forall (PreH1 : ((Z.rem (AbsDiff (x1) (x2)) x) = (0 : Int))) (PreH2 : ((AbsDiff (y1) (y2)) = (AbsDiff (y1) (y2)))) (PreH3 : ((-100000) <= x1)) (PreH4 : (x1 <= 100000)) (PreH5 : ((-100000) <= y1)) (PreH6 : (y1 <= 100000)) (PreH7 : ((-100000) <= x2)) (PreH8 : (x2 <= 100000)) (PreH9 : ((-100000) <= y2)) (PreH10 : (y2 <= 100000)) (PreH11 : (1 <= x)) (PreH12 : (x <= 100000)) (PreH13 : (1 <= y)) (PreH14 : (y <= 100000)) ,
  ((( &( "dy" ) )) # Int64 |-> ((AbsDiff (y1) (y2))))
  ** ((( &( "y2" ) )) # Int64 |-> (y2))
  ** ((( &( "y1" ) )) # Int64 |-> (y1))
  ** ((( &( "dx" ) )) # Int64 |-> ((AbsDiff (x1) (x2))))
  ** ((( &( "x2" ) )) # Int64 |-> (x2))
  ** ((( &( "x1" ) )) # Int64 |-> (x1))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "y" ) )) # Int64 |-> (y))
|--
  “ (((AbsDiff (y1) (y2)) ≠ (-9223372036854775808)) ∨ (y ≠ (-1))) ” &&
  “ (y ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_8 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (x : Int) (y : Int) ,
forall (PreH1 : ((Z.rem (AbsDiff (x1) (x2)) x) = (0 : Int))) (PreH2 : ((AbsDiff (y1) (y2)) = (AbsDiff (y1) (y2)))) (PreH3 : ((-100000) <= x1)) (PreH4 : (x1 <= 100000)) (PreH5 : ((-100000) <= y1)) (PreH6 : (y1 <= 100000)) (PreH7 : ((-100000) <= x2)) (PreH8 : (x2 <= 100000)) (PreH9 : ((-100000) <= y2)) (PreH10 : (y2 <= 100000)) (PreH11 : (1 <= x)) (PreH12 : (x <= 100000)) (PreH13 : (1 <= y)) (PreH14 : (y <= 100000)) ,
  ((( &( "dy" ) )) # Int64 |-> ((AbsDiff (y1) (y2))))
  ** ((( &( "y2" ) )) # Int64 |-> (y2))
  ** ((( &( "y1" ) )) # Int64 |-> (y1))
  ** ((( &( "dx" ) )) # Int64 |-> ((AbsDiff (x1) (x2))))
  ** ((( &( "x2" ) )) # Int64 |-> (x2))
  ** ((( &( "x1" ) )) # Int64 |-> (x1))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "y" ) )) # Int64 |-> (y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_9 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (x : Int) (y : Int) ,
forall (PreH1 : ((Z.rem (AbsDiff (x1) (x2)) x) ≠ (0 : Int))) (PreH2 : ((AbsDiff (y1) (y2)) = (AbsDiff (y1) (y2)))) (PreH3 : ((-100000) <= x1)) (PreH4 : (x1 <= 100000)) (PreH5 : ((-100000) <= y1)) (PreH6 : (y1 <= 100000)) (PreH7 : ((-100000) <= x2)) (PreH8 : (x2 <= 100000)) (PreH9 : ((-100000) <= y2)) (PreH10 : (y2 <= 100000)) (PreH11 : (1 <= x)) (PreH12 : (x <= 100000)) (PreH13 : (1 <= y)) (PreH14 : (y <= 100000)) ,
  ((( &( "dy" ) )) # Int64 |-> ((AbsDiff (y1) (y2))))
  ** ((( &( "y2" ) )) # Int64 |-> (y2))
  ** ((( &( "y1" ) )) # Int64 |-> (y1))
  ** ((( &( "dx" ) )) # Int64 |-> ((AbsDiff (x1) (x2))))
  ** ((( &( "x2" ) )) # Int64 |-> (x2))
  ** ((( &( "x1" ) )) # Int64 |-> (x1))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "y" ) )) # Int64 |-> (y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_10 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (x : Int) (y : Int) ,
forall (PreH1 : ((Z.rem (AbsDiff (y1) (y2)) y) ≠ (0 : Int))) (PreH2 : ((Z.rem (AbsDiff (x1) (x2)) x) = (0 : Int))) (PreH3 : ((AbsDiff (y1) (y2)) = (AbsDiff (y1) (y2)))) (PreH4 : ((-100000) <= x1)) (PreH5 : (x1 <= 100000)) (PreH6 : ((-100000) <= y1)) (PreH7 : (y1 <= 100000)) (PreH8 : ((-100000) <= x2)) (PreH9 : (x2 <= 100000)) (PreH10 : ((-100000) <= y2)) (PreH11 : (y2 <= 100000)) (PreH12 : (1 <= x)) (PreH13 : (x <= 100000)) (PreH14 : (1 <= y)) (PreH15 : (y <= 100000)) ,
  ((( &( "dy" ) )) # Int64 |-> ((AbsDiff (y1) (y2))))
  ** ((( &( "y2" ) )) # Int64 |-> (y2))
  ** ((( &( "y1" ) )) # Int64 |-> (y1))
  ** ((( &( "dx" ) )) # Int64 |-> ((AbsDiff (x1) (x2))))
  ** ((( &( "x2" ) )) # Int64 |-> (x2))
  ** ((( &( "x1" ) )) # Int64 |-> (x1))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "y" ) )) # Int64 |-> (y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_11 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (x : Int) (y : Int) ,
forall (PreH1 : ((Z.rem (AbsDiff (y1) (y2)) y) = (0 : Int))) (PreH2 : ((Z.rem (AbsDiff (x1) (x2)) x) = (0 : Int))) (PreH3 : ((AbsDiff (y1) (y2)) = (AbsDiff (y1) (y2)))) (PreH4 : ((-100000) <= x1)) (PreH5 : (x1 <= 100000)) (PreH6 : ((-100000) <= y1)) (PreH7 : (y1 <= 100000)) (PreH8 : ((-100000) <= x2)) (PreH9 : (x2 <= 100000)) (PreH10 : ((-100000) <= y2)) (PreH11 : (y2 <= 100000)) (PreH12 : (1 <= x)) (PreH13 : (x <= 100000)) (PreH14 : (1 <= y)) (PreH15 : (y <= 100000)) ,
  ((( &( "dy" ) )) # Int64 |-> ((AbsDiff (y1) (y2))))
  ** ((( &( "y2" ) )) # Int64 |-> (y2))
  ** ((( &( "y1" ) )) # Int64 |-> (y1))
  ** ((( &( "dx" ) )) # Int64 |-> ((AbsDiff (x1) (x2))))
  ** ((( &( "x2" ) )) # Int64 |-> (x2))
  ** ((( &( "x1" ) )) # Int64 |-> (x1))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "y" ) )) # Int64 |-> (y))
|--
  “ (((Z.quot (AbsDiff (y1) (y2)) y) ≠ (-9223372036854775808)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_12 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (x : Int) (y : Int) ,
forall (PreH1 : ((Z.rem (AbsDiff (y1) (y2)) y) = (0 : Int))) (PreH2 : ((Z.rem (AbsDiff (x1) (x2)) x) = (0 : Int))) (PreH3 : ((AbsDiff (y1) (y2)) = (AbsDiff (y1) (y2)))) (PreH4 : ((-100000) <= x1)) (PreH5 : (x1 <= 100000)) (PreH6 : ((-100000) <= y1)) (PreH7 : (y1 <= 100000)) (PreH8 : ((-100000) <= x2)) (PreH9 : (x2 <= 100000)) (PreH10 : ((-100000) <= y2)) (PreH11 : (y2 <= 100000)) (PreH12 : (1 <= x)) (PreH13 : (x <= 100000)) (PreH14 : (1 <= y)) (PreH15 : (y <= 100000)) ,
  ((( &( "dy" ) )) # Int64 |-> ((AbsDiff (y1) (y2))))
  ** ((( &( "y2" ) )) # Int64 |-> (y2))
  ** ((( &( "y1" ) )) # Int64 |-> (y1))
  ** ((( &( "dx" ) )) # Int64 |-> ((AbsDiff (x1) (x2))))
  ** ((( &( "x2" ) )) # Int64 |-> (x2))
  ** ((( &( "x1" ) )) # Int64 |-> (x1))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "y" ) )) # Int64 |-> (y))
|--
  “ (((AbsDiff (y1) (y2)) ≠ (-9223372036854775808)) ∨ (y ≠ (-1))) ” &&
  “ (y ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_13 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (x : Int) (y : Int) ,
forall (PreH1 : ((Z.rem (AbsDiff (y1) (y2)) y) = (0 : Int))) (PreH2 : ((Z.rem (AbsDiff (x1) (x2)) x) = (0 : Int))) (PreH3 : ((AbsDiff (y1) (y2)) = (AbsDiff (y1) (y2)))) (PreH4 : ((-100000) <= x1)) (PreH5 : (x1 <= 100000)) (PreH6 : ((-100000) <= y1)) (PreH7 : (y1 <= 100000)) (PreH8 : ((-100000) <= x2)) (PreH9 : (x2 <= 100000)) (PreH10 : ((-100000) <= y2)) (PreH11 : (y2 <= 100000)) (PreH12 : (1 <= x)) (PreH13 : (x <= 100000)) (PreH14 : (1 <= y)) (PreH15 : (y <= 100000)) ,
  ((( &( "dy" ) )) # Int64 |-> ((AbsDiff (y1) (y2))))
  ** ((( &( "y2" ) )) # Int64 |-> (y2))
  ** ((( &( "y1" ) )) # Int64 |-> (y1))
  ** ((( &( "dx" ) )) # Int64 |-> ((AbsDiff (x1) (x2))))
  ** ((( &( "x2" ) )) # Int64 |-> (x2))
  ** ((( &( "x1" ) )) # Int64 |-> (x1))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "y" ) )) # Int64 |-> (y))
|--
  “ (((Z.quot (AbsDiff (x1) (x2)) x) ≠ (-9223372036854775808)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_14 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (x : Int) (y : Int) ,
forall (PreH1 : ((Z.rem (AbsDiff (y1) (y2)) y) = (0 : Int))) (PreH2 : ((Z.rem (AbsDiff (x1) (x2)) x) = (0 : Int))) (PreH3 : ((AbsDiff (y1) (y2)) = (AbsDiff (y1) (y2)))) (PreH4 : ((-100000) <= x1)) (PreH5 : (x1 <= 100000)) (PreH6 : ((-100000) <= y1)) (PreH7 : (y1 <= 100000)) (PreH8 : ((-100000) <= x2)) (PreH9 : (x2 <= 100000)) (PreH10 : ((-100000) <= y2)) (PreH11 : (y2 <= 100000)) (PreH12 : (1 <= x)) (PreH13 : (x <= 100000)) (PreH14 : (1 <= y)) (PreH15 : (y <= 100000)) ,
  ((( &( "dy" ) )) # Int64 |-> ((AbsDiff (y1) (y2))))
  ** ((( &( "y2" ) )) # Int64 |-> (y2))
  ** ((( &( "y1" ) )) # Int64 |-> (y1))
  ** ((( &( "dx" ) )) # Int64 |-> ((AbsDiff (x1) (x2))))
  ** ((( &( "x2" ) )) # Int64 |-> (x2))
  ** ((( &( "x1" ) )) # Int64 |-> (x1))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "y" ) )) # Int64 |-> (y))
|--
  “ (((AbsDiff (x1) (x2)) ≠ (-9223372036854775808)) ∨ (x ≠ (-1))) ” &&
  “ (x ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_15 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (x : Int) (y : Int) ,
forall (PreH1 : ((Z.rem (AbsDiff (y1) (y2)) y) = (0 : Int))) (PreH2 : ((Z.rem (AbsDiff (x1) (x2)) x) = (0 : Int))) (PreH3 : ((AbsDiff (y1) (y2)) = (AbsDiff (y1) (y2)))) (PreH4 : ((-100000) <= x1)) (PreH5 : (x1 <= 100000)) (PreH6 : ((-100000) <= y1)) (PreH7 : (y1 <= 100000)) (PreH8 : ((-100000) <= x2)) (PreH9 : (x2 <= 100000)) (PreH10 : ((-100000) <= y2)) (PreH11 : (y2 <= 100000)) (PreH12 : (1 <= x)) (PreH13 : (x <= 100000)) (PreH14 : (1 <= y)) (PreH15 : (y <= 100000)) ,
  ((( &( "dy" ) )) # Int64 |-> ((AbsDiff (y1) (y2))))
  ** ((( &( "y2" ) )) # Int64 |-> (y2))
  ** ((( &( "y1" ) )) # Int64 |-> (y1))
  ** ((( &( "dx" ) )) # Int64 |-> ((AbsDiff (x1) (x2))))
  ** ((( &( "x2" ) )) # Int64 |-> (x2))
  ** ((( &( "x1" ) )) # Int64 |-> (x1))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "y" ) )) # Int64 |-> (y))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_16 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (x : Int) (y : Int) ,
forall (PreH1 : ((Z.rem (AbsDiff (y1) (y2)) y) = (0 : Int))) (PreH2 : ((Z.rem (AbsDiff (x1) (x2)) x) = (0 : Int))) (PreH3 : ((AbsDiff (y1) (y2)) = (AbsDiff (y1) (y2)))) (PreH4 : ((-100000) <= x1)) (PreH5 : (x1 <= 100000)) (PreH6 : ((-100000) <= y1)) (PreH7 : (y1 <= 100000)) (PreH8 : ((-100000) <= x2)) (PreH9 : (x2 <= 100000)) (PreH10 : ((-100000) <= y2)) (PreH11 : (y2 <= 100000)) (PreH12 : (1 <= x)) (PreH13 : (x <= 100000)) (PreH14 : (1 <= y)) (PreH15 : (y <= 100000)) ,
  ((( &( "dy" ) )) # Int64 |-> ((AbsDiff (y1) (y2))))
  ** ((( &( "y2" ) )) # Int64 |-> (y2))
  ** ((( &( "y1" ) )) # Int64 |-> (y1))
  ** ((( &( "dx" ) )) # Int64 |-> ((AbsDiff (x1) (x2))))
  ** ((( &( "x2" ) )) # Int64 |-> (x2))
  ** ((( &( "x1" ) )) # Int64 |-> (x1))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "y" ) )) # Int64 |-> (y))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_entail_wit_1_1 : Prop :=
  (
forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (x : Int) (y : Int) ,
forall (PreH1 : (x1 >= x2)) (PreH2 : ((-100000) <= x1)) (PreH3 : (x1 <= 100000)) (PreH4 : ((-100000) <= y1)) (PreH5 : (y1 <= 100000)) (PreH6 : ((-100000) <= x2)) (PreH7 : (x2 <= 100000)) (PreH8 : ((-100000) <= y2)) (PreH9 : (y2 <= 100000)) (PreH10 : (1 <= x)) (PreH11 : (x <= 100000)) (PreH12 : (1 <= y)) (PreH13 : (y <= 100000)) ,
  ((( &( "dx" ) )) # Int64 |-> ((x1 - x2)))
|--
  “ ((AbsDiff (x1) (x2)) = (AbsDiff (x1) (x2))) ” &&
  “ ((-100000) <= x1) ” &&
  “ (x1 <= 100000) ” &&
  “ ((-100000) <= y1) ” &&
  “ (y1 <= 100000) ” &&
  “ ((-100000) <= x2) ” &&
  “ (x2 <= 100000) ” &&
  “ ((-100000) <= y2) ” &&
  “ (y2 <= 100000) ” &&
  “ (1 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= y) ” &&
  “ (y <= 100000) ”
  &&  ((( &( "dx" ) )) # Int64 |-> ((AbsDiff (x1) (x2))))
) ∨
(
forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (x : Int) (y : Int) ,
forall (PreH1 : (x1 >= x2)) (PreH2 : ((-100000) <= x1)) (PreH3 : (x1 <= 100000)) (PreH4 : ((-100000) <= y1)) (PreH5 : (y1 <= 100000)) (PreH6 : ((-100000) <= x2)) (PreH7 : (x2 <= 100000)) (PreH8 : ((-100000) <= y2)) (PreH9 : (y2 <= 100000)) (PreH10 : (1 <= x)) (PreH11 : (x <= 100000)) (PreH12 : (1 <= y)) (PreH13 : (y <= 100000)) ,
  TT && emp 
|--
  “ ((x1 - x2) = (AbsDiff (x1) (x2))) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_1_split_goal_1 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (x : Int) (y : Int) ,
forall (PreH1 : (x1 >= x2)) (PreH2 : ((-100000) <= x1)) (PreH3 : (x1 <= 100000)) (PreH4 : ((-100000) <= y1)) (PreH5 : (y1 <= 100000)) (PreH6 : ((-100000) <= x2)) (PreH7 : (x2 <= 100000)) (PreH8 : ((-100000) <= y2)) (PreH9 : (y2 <= 100000)) (PreH10 : (1 <= x)) (PreH11 : (x <= 100000)) (PreH12 : (1 <= y)) (PreH13 : (y <= 100000)) ,
  ((x1 - x2) = (AbsDiff (x1) (x2)))

noncomputable def solver_entail_wit_1_2 : Prop :=
  (
forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (x : Int) (y : Int) ,
forall (PreH1 : (x1 < x2)) (PreH2 : ((-100000) <= x1)) (PreH3 : (x1 <= 100000)) (PreH4 : ((-100000) <= y1)) (PreH5 : (y1 <= 100000)) (PreH6 : ((-100000) <= x2)) (PreH7 : (x2 <= 100000)) (PreH8 : ((-100000) <= y2)) (PreH9 : (y2 <= 100000)) (PreH10 : (1 <= x)) (PreH11 : (x <= 100000)) (PreH12 : (1 <= y)) (PreH13 : (y <= 100000)) ,
  ((( &( "dx" ) )) # Int64 |-> ((x2 - x1)))
|--
  “ ((AbsDiff (x1) (x2)) = (AbsDiff (x1) (x2))) ” &&
  “ ((-100000) <= x1) ” &&
  “ (x1 <= 100000) ” &&
  “ ((-100000) <= y1) ” &&
  “ (y1 <= 100000) ” &&
  “ ((-100000) <= x2) ” &&
  “ (x2 <= 100000) ” &&
  “ ((-100000) <= y2) ” &&
  “ (y2 <= 100000) ” &&
  “ (1 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= y) ” &&
  “ (y <= 100000) ”
  &&  ((( &( "dx" ) )) # Int64 |-> ((AbsDiff (x1) (x2))))
) ∨
(
forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (x : Int) (y : Int) ,
forall (PreH1 : (x1 < x2)) (PreH2 : ((-100000) <= x1)) (PreH3 : (x1 <= 100000)) (PreH4 : ((-100000) <= y1)) (PreH5 : (y1 <= 100000)) (PreH6 : ((-100000) <= x2)) (PreH7 : (x2 <= 100000)) (PreH8 : ((-100000) <= y2)) (PreH9 : (y2 <= 100000)) (PreH10 : (1 <= x)) (PreH11 : (x <= 100000)) (PreH12 : (1 <= y)) (PreH13 : (y <= 100000)) ,
  TT && emp 
|--
  “ ((x2 - x1) = (AbsDiff (x1) (x2))) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_2_split_goal_1 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (x : Int) (y : Int) ,
forall (PreH1 : (x1 < x2)) (PreH2 : ((-100000) <= x1)) (PreH3 : (x1 <= 100000)) (PreH4 : ((-100000) <= y1)) (PreH5 : (y1 <= 100000)) (PreH6 : ((-100000) <= x2)) (PreH7 : (x2 <= 100000)) (PreH8 : ((-100000) <= y2)) (PreH9 : (y2 <= 100000)) (PreH10 : (1 <= x)) (PreH11 : (x <= 100000)) (PreH12 : (1 <= y)) (PreH13 : (y <= 100000)) ,
  ((x2 - x1) = (AbsDiff (x1) (x2)))

noncomputable def solver_entail_wit_2_1 : Prop :=
  (
forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (x : Int) (y : Int) ,
forall (PreH1 : (y1 >= y2)) (PreH2 : ((AbsDiff (x1) (x2)) = (AbsDiff (x1) (x2)))) (PreH3 : ((-100000) <= x1)) (PreH4 : (x1 <= 100000)) (PreH5 : ((-100000) <= y1)) (PreH6 : (y1 <= 100000)) (PreH7 : ((-100000) <= x2)) (PreH8 : (x2 <= 100000)) (PreH9 : ((-100000) <= y2)) (PreH10 : (y2 <= 100000)) (PreH11 : (1 <= x)) (PreH12 : (x <= 100000)) (PreH13 : (1 <= y)) (PreH14 : (y <= 100000)) ,
  ((( &( "dy" ) )) # Int64 |-> ((y1 - y2)))
|--
  “ ((AbsDiff (y1) (y2)) = (AbsDiff (y1) (y2))) ” &&
  “ ((-100000) <= x1) ” &&
  “ (x1 <= 100000) ” &&
  “ ((-100000) <= y1) ” &&
  “ (y1 <= 100000) ” &&
  “ ((-100000) <= x2) ” &&
  “ (x2 <= 100000) ” &&
  “ ((-100000) <= y2) ” &&
  “ (y2 <= 100000) ” &&
  “ (1 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= y) ” &&
  “ (y <= 100000) ”
  &&  ((( &( "dy" ) )) # Int64 |-> ((AbsDiff (y1) (y2))))
) ∨
(
forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (x : Int) (y : Int) ,
forall (PreH1 : (y1 >= y2)) (PreH2 : ((-100000) <= x1)) (PreH3 : (x1 <= 100000)) (PreH4 : ((-100000) <= y1)) (PreH5 : (y1 <= 100000)) (PreH6 : ((-100000) <= x2)) (PreH7 : (x2 <= 100000)) (PreH8 : ((-100000) <= y2)) (PreH9 : (y2 <= 100000)) (PreH10 : (1 <= x)) (PreH11 : (x <= 100000)) (PreH12 : (1 <= y)) (PreH13 : (y <= 100000)) ,
  TT && emp 
|--
  “ ((y1 - y2) = (AbsDiff (y1) (y2))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_1_split_goal_1 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (x : Int) (y : Int) ,
forall (PreH1 : (y1 >= y2)) (PreH2 : ((-100000) <= x1)) (PreH3 : (x1 <= 100000)) (PreH4 : ((-100000) <= y1)) (PreH5 : (y1 <= 100000)) (PreH6 : ((-100000) <= x2)) (PreH7 : (x2 <= 100000)) (PreH8 : ((-100000) <= y2)) (PreH9 : (y2 <= 100000)) (PreH10 : (1 <= x)) (PreH11 : (x <= 100000)) (PreH12 : (1 <= y)) (PreH13 : (y <= 100000)) ,
  ((y1 - y2) = (AbsDiff (y1) (y2)))

noncomputable def solver_entail_wit_2_2 : Prop :=
  (
forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (x : Int) (y : Int) ,
forall (PreH1 : (y1 < y2)) (PreH2 : ((AbsDiff (x1) (x2)) = (AbsDiff (x1) (x2)))) (PreH3 : ((-100000) <= x1)) (PreH4 : (x1 <= 100000)) (PreH5 : ((-100000) <= y1)) (PreH6 : (y1 <= 100000)) (PreH7 : ((-100000) <= x2)) (PreH8 : (x2 <= 100000)) (PreH9 : ((-100000) <= y2)) (PreH10 : (y2 <= 100000)) (PreH11 : (1 <= x)) (PreH12 : (x <= 100000)) (PreH13 : (1 <= y)) (PreH14 : (y <= 100000)) ,
  ((( &( "dy" ) )) # Int64 |-> ((y2 - y1)))
|--
  “ ((AbsDiff (y1) (y2)) = (AbsDiff (y1) (y2))) ” &&
  “ ((-100000) <= x1) ” &&
  “ (x1 <= 100000) ” &&
  “ ((-100000) <= y1) ” &&
  “ (y1 <= 100000) ” &&
  “ ((-100000) <= x2) ” &&
  “ (x2 <= 100000) ” &&
  “ ((-100000) <= y2) ” &&
  “ (y2 <= 100000) ” &&
  “ (1 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= y) ” &&
  “ (y <= 100000) ”
  &&  ((( &( "dy" ) )) # Int64 |-> ((AbsDiff (y1) (y2))))
) ∨
(
forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (x : Int) (y : Int) ,
forall (PreH1 : (y1 < y2)) (PreH2 : ((-100000) <= x1)) (PreH3 : (x1 <= 100000)) (PreH4 : ((-100000) <= y1)) (PreH5 : (y1 <= 100000)) (PreH6 : ((-100000) <= x2)) (PreH7 : (x2 <= 100000)) (PreH8 : ((-100000) <= y2)) (PreH9 : (y2 <= 100000)) (PreH10 : (1 <= x)) (PreH11 : (x <= 100000)) (PreH12 : (1 <= y)) (PreH13 : (y <= 100000)) ,
  TT && emp 
|--
  “ ((y2 - y1) = (AbsDiff (y1) (y2))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_2_split_goal_1 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (x : Int) (y : Int) ,
forall (PreH1 : (y1 < y2)) (PreH2 : ((-100000) <= x1)) (PreH3 : (x1 <= 100000)) (PreH4 : ((-100000) <= y1)) (PreH5 : (y1 <= 100000)) (PreH6 : ((-100000) <= x2)) (PreH7 : (x2 <= 100000)) (PreH8 : ((-100000) <= y2)) (PreH9 : (y2 <= 100000)) (PreH10 : (1 <= x)) (PreH11 : (x <= 100000)) (PreH12 : (1 <= y)) (PreH13 : (y <= 100000)) ,
  ((y2 - y1) = (AbsDiff (y1) (y2)))

noncomputable def solver_return_wit_1 : Prop :=
  (
forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (x : Int) (y : Int) ,
forall (PreH1 : ((Z.rem (Z.quot (AbsDiff (x1) (x2)) x) 2) ≠ (Z.rem (Z.quot (AbsDiff (y1) (y2)) y) 2))) (PreH2 : ((Z.rem (AbsDiff (y1) (y2)) y) = (0 : Int))) (PreH3 : ((Z.rem (AbsDiff (x1) (x2)) x) = (0 : Int))) (PreH4 : ((AbsDiff (y1) (y2)) = (AbsDiff (y1) (y2)))) (PreH5 : ((-100000) <= x1)) (PreH6 : (x1 <= 100000)) (PreH7 : ((-100000) <= y1)) (PreH8 : (y1 <= 100000)) (PreH9 : ((-100000) <= x2)) (PreH10 : (x2 <= 100000)) (PreH11 : ((-100000) <= y2)) (PreH12 : (y2 <= 100000)) (PreH13 : (1 <= x)) (PreH14 : (x <= 100000)) (PreH15 : (1 <= y)) (PreH16 : (y <= 100000)) ,
  TT && emp 
|--
  “ (Spec x1 y1 x2 y2 x y (0 : Int)) ”
  &&  emp
) ∨
(
forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (x : Int) (y : Int) ,
forall (PreH1 : ((Z.rem (Z.quot (AbsDiff (x1) (x2)) x) 2) ≠ (Z.rem (Z.quot (AbsDiff (y1) (y2)) y) 2))) (PreH2 : ((Z.rem (AbsDiff (y1) (y2)) y) = (0 : Int))) (PreH3 : ((Z.rem (AbsDiff (x1) (x2)) x) = (0 : Int))) (PreH4 : ((-100000) <= x1)) (PreH5 : (x1 <= 100000)) (PreH6 : ((-100000) <= y1)) (PreH7 : (y1 <= 100000)) (PreH8 : ((-100000) <= x2)) (PreH9 : (x2 <= 100000)) (PreH10 : ((-100000) <= y2)) (PreH11 : (y2 <= 100000)) (PreH12 : (1 <= x)) (PreH13 : (x <= 100000)) (PreH14 : (1 <= y)) (PreH15 : (y <= 100000)) ,
  TT && emp 
|--
  “ (Spec x1 y1 x2 y2 x y (0 : Int)) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (x : Int) (y : Int) ,
forall (PreH1 : ((Z.rem (Z.quot (AbsDiff (x1) (x2)) x) 2) ≠ (Z.rem (Z.quot (AbsDiff (y1) (y2)) y) 2))) (PreH2 : ((Z.rem (AbsDiff (y1) (y2)) y) = (0 : Int))) (PreH3 : ((Z.rem (AbsDiff (x1) (x2)) x) = (0 : Int))) (PreH4 : ((-100000) <= x1)) (PreH5 : (x1 <= 100000)) (PreH6 : ((-100000) <= y1)) (PreH7 : (y1 <= 100000)) (PreH8 : ((-100000) <= x2)) (PreH9 : (x2 <= 100000)) (PreH10 : ((-100000) <= y2)) (PreH11 : (y2 <= 100000)) (PreH12 : (1 <= x)) (PreH13 : (x <= 100000)) (PreH14 : (1 <= y)) (PreH15 : (y <= 100000)) ,
  (Spec x1 y1 x2 y2 x y (0 : Int))

noncomputable def solver_return_wit_2 : Prop :=
  (
forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (x : Int) (y : Int) ,
forall (PreH1 : ((Z.rem (Z.quot (AbsDiff (x1) (x2)) x) 2) = (Z.rem (Z.quot (AbsDiff (y1) (y2)) y) 2))) (PreH2 : ((Z.rem (AbsDiff (y1) (y2)) y) = (0 : Int))) (PreH3 : ((Z.rem (AbsDiff (x1) (x2)) x) = (0 : Int))) (PreH4 : ((AbsDiff (y1) (y2)) = (AbsDiff (y1) (y2)))) (PreH5 : ((-100000) <= x1)) (PreH6 : (x1 <= 100000)) (PreH7 : ((-100000) <= y1)) (PreH8 : (y1 <= 100000)) (PreH9 : ((-100000) <= x2)) (PreH10 : (x2 <= 100000)) (PreH11 : ((-100000) <= y2)) (PreH12 : (y2 <= 100000)) (PreH13 : (1 <= x)) (PreH14 : (x <= 100000)) (PreH15 : (1 <= y)) (PreH16 : (y <= 100000)) ,
  TT && emp 
|--
  “ (Spec x1 y1 x2 y2 x y 1) ”
  &&  emp
) ∨
(
forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (x : Int) (y : Int) ,
forall (PreH1 : ((Z.rem (Z.quot (AbsDiff (x1) (x2)) x) 2) = (Z.rem (Z.quot (AbsDiff (y1) (y2)) y) 2))) (PreH2 : ((Z.rem (AbsDiff (y1) (y2)) y) = (0 : Int))) (PreH3 : ((Z.rem (AbsDiff (x1) (x2)) x) = (0 : Int))) (PreH4 : ((-100000) <= x1)) (PreH5 : (x1 <= 100000)) (PreH6 : ((-100000) <= y1)) (PreH7 : (y1 <= 100000)) (PreH8 : ((-100000) <= x2)) (PreH9 : (x2 <= 100000)) (PreH10 : ((-100000) <= y2)) (PreH11 : (y2 <= 100000)) (PreH12 : (1 <= x)) (PreH13 : (x <= 100000)) (PreH14 : (1 <= y)) (PreH15 : (y <= 100000)) ,
  TT && emp 
|--
  “ (Spec x1 y1 x2 y2 x y 1) ”
  &&  emp
)

noncomputable def solver_return_wit_2_split_goal_1 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (x : Int) (y : Int) ,
forall (PreH1 : ((Z.rem (Z.quot (AbsDiff (x1) (x2)) x) 2) = (Z.rem (Z.quot (AbsDiff (y1) (y2)) y) 2))) (PreH2 : ((Z.rem (AbsDiff (y1) (y2)) y) = (0 : Int))) (PreH3 : ((Z.rem (AbsDiff (x1) (x2)) x) = (0 : Int))) (PreH4 : ((-100000) <= x1)) (PreH5 : (x1 <= 100000)) (PreH6 : ((-100000) <= y1)) (PreH7 : (y1 <= 100000)) (PreH8 : ((-100000) <= x2)) (PreH9 : (x2 <= 100000)) (PreH10 : ((-100000) <= y2)) (PreH11 : (y2 <= 100000)) (PreH12 : (1 <= x)) (PreH13 : (x <= 100000)) (PreH14 : (1 <= y)) (PreH15 : (y <= 100000)) ,
  (Spec x1 y1 x2 y2 x y 1)

noncomputable def solver_return_wit_3 : Prop :=
  (
forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (x : Int) (y : Int) ,
forall (PreH1 : ((Z.rem (AbsDiff (x1) (x2)) x) ≠ (0 : Int))) (PreH2 : ((AbsDiff (y1) (y2)) = (AbsDiff (y1) (y2)))) (PreH3 : ((-100000) <= x1)) (PreH4 : (x1 <= 100000)) (PreH5 : ((-100000) <= y1)) (PreH6 : (y1 <= 100000)) (PreH7 : ((-100000) <= x2)) (PreH8 : (x2 <= 100000)) (PreH9 : ((-100000) <= y2)) (PreH10 : (y2 <= 100000)) (PreH11 : (1 <= x)) (PreH12 : (x <= 100000)) (PreH13 : (1 <= y)) (PreH14 : (y <= 100000)) ,
  TT && emp 
|--
  “ (Spec x1 y1 x2 y2 x y (0 : Int)) ”
  &&  emp
) ∨
(
forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (x : Int) (y : Int) ,
forall (PreH1 : ((Z.rem (AbsDiff (x1) (x2)) x) ≠ (0 : Int))) (PreH2 : ((-100000) <= x1)) (PreH3 : (x1 <= 100000)) (PreH4 : ((-100000) <= y1)) (PreH5 : (y1 <= 100000)) (PreH6 : ((-100000) <= x2)) (PreH7 : (x2 <= 100000)) (PreH8 : ((-100000) <= y2)) (PreH9 : (y2 <= 100000)) (PreH10 : (1 <= x)) (PreH11 : (x <= 100000)) (PreH12 : (1 <= y)) (PreH13 : (y <= 100000)) ,
  TT && emp 
|--
  “ (Spec x1 y1 x2 y2 x y (0 : Int)) ”
  &&  emp
)

noncomputable def solver_return_wit_3_split_goal_1 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (x : Int) (y : Int) ,
forall (PreH1 : ((Z.rem (AbsDiff (x1) (x2)) x) ≠ (0 : Int))) (PreH2 : ((-100000) <= x1)) (PreH3 : (x1 <= 100000)) (PreH4 : ((-100000) <= y1)) (PreH5 : (y1 <= 100000)) (PreH6 : ((-100000) <= x2)) (PreH7 : (x2 <= 100000)) (PreH8 : ((-100000) <= y2)) (PreH9 : (y2 <= 100000)) (PreH10 : (1 <= x)) (PreH11 : (x <= 100000)) (PreH12 : (1 <= y)) (PreH13 : (y <= 100000)) ,
  (Spec x1 y1 x2 y2 x y (0 : Int))

noncomputable def solver_return_wit_4 : Prop :=
  (
forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (x : Int) (y : Int) ,
forall (PreH1 : ((Z.rem (AbsDiff (y1) (y2)) y) ≠ (0 : Int))) (PreH2 : ((Z.rem (AbsDiff (x1) (x2)) x) = (0 : Int))) (PreH3 : ((AbsDiff (y1) (y2)) = (AbsDiff (y1) (y2)))) (PreH4 : ((-100000) <= x1)) (PreH5 : (x1 <= 100000)) (PreH6 : ((-100000) <= y1)) (PreH7 : (y1 <= 100000)) (PreH8 : ((-100000) <= x2)) (PreH9 : (x2 <= 100000)) (PreH10 : ((-100000) <= y2)) (PreH11 : (y2 <= 100000)) (PreH12 : (1 <= x)) (PreH13 : (x <= 100000)) (PreH14 : (1 <= y)) (PreH15 : (y <= 100000)) ,
  TT && emp 
|--
  “ (Spec x1 y1 x2 y2 x y (0 : Int)) ”
  &&  emp
) ∨
(
forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (x : Int) (y : Int) ,
forall (PreH1 : ((Z.rem (AbsDiff (y1) (y2)) y) ≠ (0 : Int))) (PreH2 : ((Z.rem (AbsDiff (x1) (x2)) x) = (0 : Int))) (PreH3 : ((-100000) <= x1)) (PreH4 : (x1 <= 100000)) (PreH5 : ((-100000) <= y1)) (PreH6 : (y1 <= 100000)) (PreH7 : ((-100000) <= x2)) (PreH8 : (x2 <= 100000)) (PreH9 : ((-100000) <= y2)) (PreH10 : (y2 <= 100000)) (PreH11 : (1 <= x)) (PreH12 : (x <= 100000)) (PreH13 : (1 <= y)) (PreH14 : (y <= 100000)) ,
  TT && emp 
|--
  “ (Spec x1 y1 x2 y2 x y (0 : Int)) ”
  &&  emp
)

noncomputable def solver_return_wit_4_split_goal_1 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (x : Int) (y : Int) ,
forall (PreH1 : ((Z.rem (AbsDiff (y1) (y2)) y) ≠ (0 : Int))) (PreH2 : ((Z.rem (AbsDiff (x1) (x2)) x) = (0 : Int))) (PreH3 : ((-100000) <= x1)) (PreH4 : (x1 <= 100000)) (PreH5 : ((-100000) <= y1)) (PreH6 : (y1 <= 100000)) (PreH7 : ((-100000) <= x2)) (PreH8 : (x2 <= 100000)) (PreH9 : ((-100000) <= y2)) (PreH10 : (y2 <= 100000)) (PreH11 : (1 <= x)) (PreH12 : (x <= 100000)) (PreH13 : (1 <= y)) (PreH14 : (y <= 100000)) ,
  (Spec x1 y1 x2 y2 x y (0 : Int))


structure VC_Correct : Type where
  proof_of_solver_safety_wit_1 : solver_safety_wit_1
  proof_of_solver_safety_wit_2 : solver_safety_wit_2
  proof_of_solver_safety_wit_3 : solver_safety_wit_3
  proof_of_solver_safety_wit_4 : solver_safety_wit_4
  proof_of_solver_safety_wit_5 : solver_safety_wit_5
  proof_of_solver_safety_wit_6 : solver_safety_wit_6
  proof_of_solver_safety_wit_7 : solver_safety_wit_7
  proof_of_solver_safety_wit_8 : solver_safety_wit_8
  proof_of_solver_safety_wit_9 : solver_safety_wit_9
  proof_of_solver_safety_wit_10 : solver_safety_wit_10
  proof_of_solver_safety_wit_11 : solver_safety_wit_11
  proof_of_solver_safety_wit_12 : solver_safety_wit_12
  proof_of_solver_safety_wit_13 : solver_safety_wit_13
  proof_of_solver_safety_wit_14 : solver_safety_wit_14
  proof_of_solver_safety_wit_15 : solver_safety_wit_15
  proof_of_solver_safety_wit_16 : solver_safety_wit_16
  proof_of_solver_entail_wit_1_1 : solver_entail_wit_1_1
  proof_of_solver_entail_wit_1_2 : solver_entail_wit_1_2
  proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1
  proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2
  proof_of_solver_return_wit_1 : solver_return_wit_1
  proof_of_solver_return_wit_2 : solver_return_wit_2
  proof_of_solver_return_wit_3 : solver_return_wit_3
  proof_of_solver_return_wit_4 : solver_return_wit_4

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P029_817A_treasure_hunt_goal
