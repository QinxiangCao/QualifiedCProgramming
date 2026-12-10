import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.NOIP.y2018.P5019.P5019_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.NOIP.y2018.P5019.P5019_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.NOIP.y2018.P5019.P5019_lib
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

noncomputable def P5019_safety_wit_1 : Prop :=
  forall (input : (List Int)) (depth : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) input)) ,
  ((( &( "previous" ) )) # Int |->_)
  ** ((( &( "depth" ) )) # Ptr |-> (depth))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full depth n input)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P5019_safety_wit_2 : Prop :=
  forall (input : (List Int)) (depth : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) input)) ,
  ((( &( "answer" ) )) # Int |->_)
  ** ((( &( "previous" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "depth" ) )) # Ptr |-> (depth))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full depth n input)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P5019_safety_wit_3 : Prop :=
  forall (input : (List Int)) (depth : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) input)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "answer" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "previous" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "depth" ) )) # Ptr |-> (depth))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full depth n input)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P5019_safety_wit_4 : Prop :=
  forall (input : (List Int)) (depth : Int) (n : Int) (i : Int) (previous : Int) (answer : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= previous)) (PreH7 : (previous <= 10000)) (PreH8 : (i = (0 : Int))) (PreH9 : (previous = (0 : Int))) (PreH10 : ((0 : Int) <= answer)) (PreH11 : (answer <= (10000 * i))) (PreH12 : (MinimumRoadDays ((@sublist Int) ((0 : Int)) (i) (input)) answer)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) input)) ,
  ((( &( "depth" ) )) # Ptr |-> (depth))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "previous" ) )) # Int |-> (previous))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full depth n input)
|--
  “ False ”

noncomputable def P5019_safety_wit_5 : Prop :=
  (
forall (input : (List Int)) (depth : Int) (n : Int) (i : Int) (previous : Int) (answer : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) > previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : ((0 : Int) < i)) (PreH10 : (previous = (Znth (i - 1) input (0 : Int)))) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer <= (10000 * i))) (PreH13 : (MinimumRoadDays ((@sublist Int) ((0 : Int)) (i) (input)) answer)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) input)) ,
  (intArray.full depth n input)
  ** ((( &( "current" ) )) # Int |-> ((Znth i input (0 : Int))))
  ** ((( &( "depth" ) )) # Ptr |-> (depth))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "previous" ) )) # Int |-> (previous))
  ** ((( &( "answer" ) )) # Int |-> (answer))
|--
  “ ((answer + ((Znth i input (0 : Int)) - previous)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (answer + ((Znth i input (0 : Int)) - previous))) ”
) ∨
(
forall (input : (List Int)) (depth : Int) (n : Int) (i : Int) (previous : Int) (answer : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) > previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : ((0 : Int) < i)) (PreH10 : (previous = (Znth (i - 1) input (0 : Int)))) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer <= (10000 * i))) (PreH13 : (MinimumRoadDays ((@sublist Int) ((0 : Int)) (i) (input)) answer)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) input)) ,
  (intArray.full depth n input)
  ** ((( &( "current" ) )) # Int |-> ((Znth i input (0 : Int))))
  ** ((( &( "depth" ) )) # Ptr |-> (depth))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "previous" ) )) # Int |-> (previous))
  ** ((( &( "answer" ) )) # Int |-> (answer))
|--
  “ ((answer + ((Znth i input (0 : Int)) - previous)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (answer + ((Znth i input (0 : Int)) - previous))) ”
)

noncomputable def P5019_safety_wit_5_split_goal_1 : Prop :=
  forall (input : (List Int)) (depth : Int) (n : Int) (i : Int) (previous : Int) (answer : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) > previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : ((0 : Int) < i)) (PreH10 : (previous = (Znth (i - 1) input (0 : Int)))) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer <= (10000 * i))) (PreH13 : (MinimumRoadDays ((@sublist Int) ((0 : Int)) (i) (input)) answer)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) input)) ,
  (intArray.full depth n input)
  ** ((( &( "current" ) )) # Int |-> ((Znth i input (0 : Int))))
  ** ((( &( "depth" ) )) # Ptr |-> (depth))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "previous" ) )) # Int |-> (previous))
  ** ((( &( "answer" ) )) # Int |-> (answer))
|--
  “ ((answer + ((Znth i input (0 : Int)) - previous)) <= INT_MAX) ”

noncomputable def P5019_safety_wit_5_split_goal_2 : Prop :=
  forall (input : (List Int)) (depth : Int) (n : Int) (i : Int) (previous : Int) (answer : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) > previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : ((0 : Int) < i)) (PreH10 : (previous = (Znth (i - 1) input (0 : Int)))) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer <= (10000 * i))) (PreH13 : (MinimumRoadDays ((@sublist Int) ((0 : Int)) (i) (input)) answer)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) input)) ,
  (intArray.full depth n input)
  ** ((( &( "current" ) )) # Int |-> ((Znth i input (0 : Int))))
  ** ((( &( "depth" ) )) # Ptr |-> (depth))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "previous" ) )) # Int |-> (previous))
  ** ((( &( "answer" ) )) # Int |-> (answer))
|--
  “ ((INT_MIN) <= (answer + ((Znth i input (0 : Int)) - previous))) ”

noncomputable def P5019_safety_wit_6 : Prop :=
  forall (input : (List Int)) (depth : Int) (n : Int) (i : Int) (previous : Int) (answer : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) > previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : ((0 : Int) < i)) (PreH10 : (previous = (Znth (i - 1) input (0 : Int)))) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer <= (10000 * i))) (PreH13 : (MinimumRoadDays ((@sublist Int) ((0 : Int)) (i) (input)) answer)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) input)) ,
  (intArray.full depth n input)
  ** ((( &( "current" ) )) # Int |-> ((Znth i input (0 : Int))))
  ** ((( &( "depth" ) )) # Ptr |-> (depth))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "previous" ) )) # Int |-> (previous))
  ** ((( &( "answer" ) )) # Int |-> (answer))
|--
  “ (((Znth i input (0 : Int)) - previous) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i input (0 : Int)) - previous)) ”

noncomputable def P5019_safety_wit_7 : Prop :=
  forall (input : (List Int)) (depth : Int) (n : Int) (i : Int) (previous : Int) (answer : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) > previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (i = (0 : Int))) (PreH10 : (previous = (0 : Int))) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer <= (10000 * i))) (PreH13 : (MinimumRoadDays ((@sublist Int) ((0 : Int)) (i) (input)) answer)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) input)) ,
  (intArray.full depth n input)
  ** ((( &( "current" ) )) # Int |-> ((Znth i input (0 : Int))))
  ** ((( &( "depth" ) )) # Ptr |-> (depth))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "previous" ) )) # Int |-> (previous))
  ** ((( &( "answer" ) )) # Int |-> (answer))
|--
  “ ((answer + ((Znth i input (0 : Int)) - previous)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (answer + ((Znth i input (0 : Int)) - previous))) ”

noncomputable def P5019_safety_wit_8 : Prop :=
  forall (input : (List Int)) (depth : Int) (n : Int) (i : Int) (previous : Int) (answer : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) > previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (i = (0 : Int))) (PreH10 : (previous = (0 : Int))) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer <= (10000 * i))) (PreH13 : (MinimumRoadDays ((@sublist Int) ((0 : Int)) (i) (input)) answer)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) input)) ,
  (intArray.full depth n input)
  ** ((( &( "current" ) )) # Int |-> ((Znth i input (0 : Int))))
  ** ((( &( "depth" ) )) # Ptr |-> (depth))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "previous" ) )) # Int |-> (previous))
  ** ((( &( "answer" ) )) # Int |-> (answer))
|--
  “ (((Znth i input (0 : Int)) - previous) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i input (0 : Int)) - previous)) ”

noncomputable def P5019_safety_wit_9 : Prop :=
  forall (input : (List Int)) (depth : Int) (n : Int) (i : Int) (previous : Int) (answer : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) > previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : ((0 : Int) < i)) (PreH10 : (previous = (Znth (i - 1) input (0 : Int)))) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer <= (10000 * i))) (PreH13 : (MinimumRoadDays ((@sublist Int) ((0 : Int)) (i) (input)) answer)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) input)) ,
  (intArray.full depth n input)
  ** ((( &( "depth" ) )) # Ptr |-> (depth))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "previous" ) )) # Int |-> ((Znth i input (0 : Int))))
  ** ((( &( "answer" ) )) # Int |-> ((answer + ((Znth i input (0 : Int)) - previous))))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def P5019_safety_wit_10 : Prop :=
  forall (input : (List Int)) (depth : Int) (n : Int) (i : Int) (previous : Int) (answer : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) > previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : ((0 : Int) < i)) (PreH10 : (previous = (Znth (i - 1) input (0 : Int)))) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer <= (10000 * i))) (PreH13 : (MinimumRoadDays ((@sublist Int) ((0 : Int)) (i) (input)) answer)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) input)) ,
  (intArray.full depth n input)
  ** ((( &( "depth" ) )) # Ptr |-> (depth))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "previous" ) )) # Int |-> ((Znth i input (0 : Int))))
  ** ((( &( "answer" ) )) # Int |-> ((answer + ((Znth i input (0 : Int)) - previous))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P5019_safety_wit_11 : Prop :=
  forall (input : (List Int)) (depth : Int) (n : Int) (i : Int) (previous : Int) (answer : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) > previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (i = (0 : Int))) (PreH10 : (previous = (0 : Int))) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer <= (10000 * i))) (PreH13 : (MinimumRoadDays ((@sublist Int) ((0 : Int)) (i) (input)) answer)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) input)) ,
  (intArray.full depth n input)
  ** ((( &( "depth" ) )) # Ptr |-> (depth))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "previous" ) )) # Int |-> ((Znth i input (0 : Int))))
  ** ((( &( "answer" ) )) # Int |-> ((answer + ((Znth i input (0 : Int)) - previous))))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def P5019_safety_wit_12 : Prop :=
  forall (input : (List Int)) (depth : Int) (n : Int) (i : Int) (previous : Int) (answer : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) > previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (i = (0 : Int))) (PreH10 : (previous = (0 : Int))) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer <= (10000 * i))) (PreH13 : (MinimumRoadDays ((@sublist Int) ((0 : Int)) (i) (input)) answer)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) input)) ,
  (intArray.full depth n input)
  ** ((( &( "depth" ) )) # Ptr |-> (depth))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "previous" ) )) # Int |-> ((Znth i input (0 : Int))))
  ** ((( &( "answer" ) )) # Int |-> ((answer + ((Znth i input (0 : Int)) - previous))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P5019_safety_wit_13 : Prop :=
  forall (input : (List Int)) (depth : Int) (n : Int) (i : Int) (previous : Int) (answer : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) <= previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : ((0 : Int) < i)) (PreH10 : (previous = (Znth (i - 1) input (0 : Int)))) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer <= (10000 * i))) (PreH13 : (MinimumRoadDays ((@sublist Int) ((0 : Int)) (i) (input)) answer)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) input)) ,
  (intArray.full depth n input)
  ** ((( &( "depth" ) )) # Ptr |-> (depth))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "previous" ) )) # Int |-> ((Znth i input (0 : Int))))
  ** ((( &( "answer" ) )) # Int |-> (answer))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def P5019_safety_wit_14 : Prop :=
  forall (input : (List Int)) (depth : Int) (n : Int) (i : Int) (previous : Int) (answer : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) <= previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : ((0 : Int) < i)) (PreH10 : (previous = (Znth (i - 1) input (0 : Int)))) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer <= (10000 * i))) (PreH13 : (MinimumRoadDays ((@sublist Int) ((0 : Int)) (i) (input)) answer)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) input)) ,
  (intArray.full depth n input)
  ** ((( &( "depth" ) )) # Ptr |-> (depth))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "previous" ) )) # Int |-> ((Znth i input (0 : Int))))
  ** ((( &( "answer" ) )) # Int |-> (answer))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P5019_safety_wit_15 : Prop :=
  forall (input : (List Int)) (depth : Int) (n : Int) (i : Int) (previous : Int) (answer : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) <= previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (i = (0 : Int))) (PreH10 : (previous = (0 : Int))) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer <= (10000 * i))) (PreH13 : (MinimumRoadDays ((@sublist Int) ((0 : Int)) (i) (input)) answer)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) input)) ,
  (intArray.full depth n input)
  ** ((( &( "depth" ) )) # Ptr |-> (depth))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "previous" ) )) # Int |-> ((Znth i input (0 : Int))))
  ** ((( &( "answer" ) )) # Int |-> (answer))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def P5019_safety_wit_16 : Prop :=
  forall (input : (List Int)) (depth : Int) (n : Int) (i : Int) (previous : Int) (answer : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) <= previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (i = (0 : Int))) (PreH10 : (previous = (0 : Int))) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer <= (10000 * i))) (PreH13 : (MinimumRoadDays ((@sublist Int) ((0 : Int)) (i) (input)) answer)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) input)) ,
  (intArray.full depth n input)
  ** ((( &( "depth" ) )) # Ptr |-> (depth))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "previous" ) )) # Int |-> ((Znth i input (0 : Int))))
  ** ((( &( "answer" ) )) # Int |-> (answer))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P5019_entail_wit_1 : Prop :=
  (
forall (input : (List Int)) (depth : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) input)) ,
  (intArray.full depth n input)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 10000) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (10000 * (0 : Int))) ” &&
  “ (MinimumRoadDays ((@sublist Int) ((0 : Int)) ((0 : Int)) (input)) (0 : Int)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) input) ”
  &&  (intArray.full depth n input)
) ∨
(
forall (input : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) input)) ,
  TT && emp 
|--
  “ (MinimumRoadDays ((@sublist Int) ((0 : Int)) ((0 : Int)) (input)) (0 : Int)) ”
  &&  emp
)

noncomputable def P5019_entail_wit_1_split_goal_1 : Prop :=
  forall (input : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) input)) ,
  (MinimumRoadDays ((@sublist Int) ((0 : Int)) ((0 : Int)) (input)) (0 : Int))

noncomputable def P5019_entail_wit_2_1 : Prop :=
  (
forall (input : (List Int)) (depth : Int) (n : Int) (i : Int) (previous : Int) (answer : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) > previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : ((0 : Int) < i)) (PreH10 : (previous = (Znth (i - 1) input (0 : Int)))) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer <= (10000 * i))) (PreH13 : (MinimumRoadDays ((@sublist Int) ((0 : Int)) (i) (input)) answer)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) input)) ,
  (intArray.full depth n input)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= (Znth i input (0 : Int))) ” &&
  “ ((Znth i input (0 : Int)) <= 10000) ” &&
  “ ((0 : Int) < (i + 1)) ” &&
  “ ((Znth i input (0 : Int)) = (Znth ((i + 1) - 1) input (0 : Int))) ” &&
  “ ((0 : Int) <= (answer + ((Znth i input (0 : Int)) - previous))) ” &&
  “ ((answer + ((Znth i input (0 : Int)) - previous)) <= (10000 * (i + 1))) ” &&
  “ (MinimumRoadDays ((@sublist Int) ((0 : Int)) ((i + 1)) (input)) (answer + ((Znth i input (0 : Int)) - previous))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) input) ”
  &&  (intArray.full depth n input)
) ∨
(
forall (input : (List Int)) (n : Int) (i : Int) (previous : Int) (answer : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) > previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : ((0 : Int) < i)) (PreH10 : (previous = (Znth (i - 1) input (0 : Int)))) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer <= (10000 * i))) (PreH13 : (MinimumRoadDays ((@sublist Int) ((0 : Int)) (i) (input)) answer)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) input)) ,
  TT && emp 
|--
  “ (MinimumRoadDays ((@sublist Int) ((0 : Int)) ((i + 1)) (input)) (answer + ((Znth i input (0 : Int)) - previous))) ” &&
  “ ((answer + ((Znth i input (0 : Int)) - previous)) <= (10000 * (i + 1))) ” &&
  “ ((Znth i input (0 : Int)) = (Znth ((i + 1) - 1) input (0 : Int))) ” &&
  “ ((Znth i input (0 : Int)) <= 10000) ”
  &&  emp
)

noncomputable def P5019_entail_wit_2_1_split_goal_1 : Prop :=
  forall (input : (List Int)) (n : Int) (i : Int) (previous : Int) (answer : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) > previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : ((0 : Int) < i)) (PreH10 : (previous = (Znth (i - 1) input (0 : Int)))) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer <= (10000 * i))) (PreH13 : (MinimumRoadDays ((@sublist Int) ((0 : Int)) (i) (input)) answer)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) input)) ,
  (MinimumRoadDays ((@sublist Int) ((0 : Int)) ((i + 1)) (input)) (answer + ((Znth i input (0 : Int)) - previous)))

noncomputable def P5019_entail_wit_2_1_split_goal_2 : Prop :=
  forall (input : (List Int)) (n : Int) (i : Int) (previous : Int) (answer : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) > previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : ((0 : Int) < i)) (PreH10 : (previous = (Znth (i - 1) input (0 : Int)))) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer <= (10000 * i))) (PreH13 : (MinimumRoadDays ((@sublist Int) ((0 : Int)) (i) (input)) answer)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) input)) ,
  ((answer + ((Znth i input (0 : Int)) - previous)) <= (10000 * (i + 1)))

noncomputable def P5019_entail_wit_2_1_split_goal_3 : Prop :=
  forall (input : (List Int)) (n : Int) (i : Int) (previous : Int) (answer : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) > previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : ((0 : Int) < i)) (PreH10 : (previous = (Znth (i - 1) input (0 : Int)))) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer <= (10000 * i))) (PreH13 : (MinimumRoadDays ((@sublist Int) ((0 : Int)) (i) (input)) answer)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) input)) ,
  ((Znth i input (0 : Int)) = (Znth ((i + 1) - 1) input (0 : Int)))

noncomputable def P5019_entail_wit_2_1_split_goal_4 : Prop :=
  forall (input : (List Int)) (n : Int) (i : Int) (previous : Int) (answer : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) > previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : ((0 : Int) < i)) (PreH10 : (previous = (Znth (i - 1) input (0 : Int)))) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer <= (10000 * i))) (PreH13 : (MinimumRoadDays ((@sublist Int) ((0 : Int)) (i) (input)) answer)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) input)) ,
  ((Znth i input (0 : Int)) <= 10000)

noncomputable def P5019_entail_wit_2_2 : Prop :=
  (
forall (input : (List Int)) (depth : Int) (n : Int) (i : Int) (previous : Int) (answer : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) > previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (i = (0 : Int))) (PreH10 : (previous = (0 : Int))) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer <= (10000 * i))) (PreH13 : (MinimumRoadDays ((@sublist Int) ((0 : Int)) (i) (input)) answer)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) input)) ,
  (intArray.full depth n input)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= (Znth i input (0 : Int))) ” &&
  “ ((Znth i input (0 : Int)) <= 10000) ” &&
  “ ((0 : Int) < (i + 1)) ” &&
  “ ((Znth i input (0 : Int)) = (Znth ((i + 1) - 1) input (0 : Int))) ” &&
  “ ((0 : Int) <= (answer + ((Znth i input (0 : Int)) - previous))) ” &&
  “ ((answer + ((Znth i input (0 : Int)) - previous)) <= (10000 * (i + 1))) ” &&
  “ (MinimumRoadDays ((@sublist Int) ((0 : Int)) ((i + 1)) (input)) (answer + ((Znth i input (0 : Int)) - previous))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) input) ”
  &&  (intArray.full depth n input)
) ∨
(
forall (input : (List Int)) (n : Int) (i : Int) (previous : Int) (answer : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) > previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (i = (0 : Int))) (PreH10 : (previous = (0 : Int))) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer <= (10000 * i))) (PreH13 : (MinimumRoadDays ((@sublist Int) ((0 : Int)) (i) (input)) answer)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) input)) ,
  TT && emp 
|--
  “ (MinimumRoadDays ((@sublist Int) ((0 : Int)) (((0 : Int) + 1)) (input)) (answer + ((Znth (0 : Int) input (0 : Int)) - (0 : Int)))) ” &&
  “ ((answer + ((Znth (0 : Int) input (0 : Int)) - (0 : Int))) <= (10000 * ((0 : Int) + 1))) ” &&
  “ ((Znth (0 : Int) input (0 : Int)) <= 10000) ”
  &&  emp
)

noncomputable def P5019_entail_wit_2_2_split_goal_1 : Prop :=
  forall (input : (List Int)) (n : Int) (i : Int) (previous : Int) (answer : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) > previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (i = (0 : Int))) (PreH10 : (previous = (0 : Int))) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer <= (10000 * i))) (PreH13 : (MinimumRoadDays ((@sublist Int) ((0 : Int)) (i) (input)) answer)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) input)) ,
  (MinimumRoadDays ((@sublist Int) ((0 : Int)) (((0 : Int) + 1)) (input)) (answer + ((Znth (0 : Int) input (0 : Int)) - (0 : Int))))

noncomputable def P5019_entail_wit_2_2_split_goal_2 : Prop :=
  forall (input : (List Int)) (n : Int) (i : Int) (previous : Int) (answer : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) > previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (i = (0 : Int))) (PreH10 : (previous = (0 : Int))) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer <= (10000 * i))) (PreH13 : (MinimumRoadDays ((@sublist Int) ((0 : Int)) (i) (input)) answer)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) input)) ,
  ((answer + ((Znth (0 : Int) input (0 : Int)) - (0 : Int))) <= (10000 * ((0 : Int) + 1)))

noncomputable def P5019_entail_wit_2_2_split_goal_3 : Prop :=
  forall (input : (List Int)) (n : Int) (i : Int) (previous : Int) (answer : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) > previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (i = (0 : Int))) (PreH10 : (previous = (0 : Int))) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer <= (10000 * i))) (PreH13 : (MinimumRoadDays ((@sublist Int) ((0 : Int)) (i) (input)) answer)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) input)) ,
  ((Znth (0 : Int) input (0 : Int)) <= 10000)

noncomputable def P5019_entail_wit_2_3 : Prop :=
  (
forall (input : (List Int)) (depth : Int) (n : Int) (i : Int) (previous : Int) (answer : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) <= previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : ((0 : Int) < i)) (PreH10 : (previous = (Znth (i - 1) input (0 : Int)))) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer <= (10000 * i))) (PreH13 : (MinimumRoadDays ((@sublist Int) ((0 : Int)) (i) (input)) answer)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) input)) ,
  (intArray.full depth n input)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= (Znth i input (0 : Int))) ” &&
  “ ((Znth i input (0 : Int)) <= 10000) ” &&
  “ ((0 : Int) < (i + 1)) ” &&
  “ ((Znth i input (0 : Int)) = (Znth ((i + 1) - 1) input (0 : Int))) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= (10000 * (i + 1))) ” &&
  “ (MinimumRoadDays ((@sublist Int) ((0 : Int)) ((i + 1)) (input)) answer) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) input) ”
  &&  (intArray.full depth n input)
) ∨
(
forall (input : (List Int)) (n : Int) (i : Int) (previous : Int) (answer : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) <= previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : ((0 : Int) < i)) (PreH10 : (previous = (Znth (i - 1) input (0 : Int)))) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer <= (10000 * i))) (PreH13 : (MinimumRoadDays ((@sublist Int) ((0 : Int)) (i) (input)) answer)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) input)) ,
  TT && emp 
|--
  “ (MinimumRoadDays ((@sublist Int) ((0 : Int)) ((i + 1)) (input)) answer) ” &&
  “ ((Znth i input (0 : Int)) = (Znth ((i + 1) - 1) input (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth i input (0 : Int))) ”
  &&  emp
)

noncomputable def P5019_entail_wit_2_3_split_goal_1 : Prop :=
  forall (input : (List Int)) (n : Int) (i : Int) (previous : Int) (answer : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) <= previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : ((0 : Int) < i)) (PreH10 : (previous = (Znth (i - 1) input (0 : Int)))) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer <= (10000 * i))) (PreH13 : (MinimumRoadDays ((@sublist Int) ((0 : Int)) (i) (input)) answer)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) input)) ,
  (MinimumRoadDays ((@sublist Int) ((0 : Int)) ((i + 1)) (input)) answer)

noncomputable def P5019_entail_wit_2_3_split_goal_2 : Prop :=
  forall (input : (List Int)) (n : Int) (i : Int) (previous : Int) (answer : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) <= previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : ((0 : Int) < i)) (PreH10 : (previous = (Znth (i - 1) input (0 : Int)))) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer <= (10000 * i))) (PreH13 : (MinimumRoadDays ((@sublist Int) ((0 : Int)) (i) (input)) answer)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) input)) ,
  ((Znth i input (0 : Int)) = (Znth ((i + 1) - 1) input (0 : Int)))

noncomputable def P5019_entail_wit_2_3_split_goal_3 : Prop :=
  forall (input : (List Int)) (n : Int) (i : Int) (previous : Int) (answer : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) <= previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : ((0 : Int) < i)) (PreH10 : (previous = (Znth (i - 1) input (0 : Int)))) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer <= (10000 * i))) (PreH13 : (MinimumRoadDays ((@sublist Int) ((0 : Int)) (i) (input)) answer)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) input)) ,
  ((0 : Int) <= (Znth i input (0 : Int)))

noncomputable def P5019_entail_wit_2_4 : Prop :=
  (
forall (input : (List Int)) (depth : Int) (n : Int) (i : Int) (previous : Int) (answer : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) <= previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (i = (0 : Int))) (PreH10 : (previous = (0 : Int))) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer <= (10000 * i))) (PreH13 : (MinimumRoadDays ((@sublist Int) ((0 : Int)) (i) (input)) answer)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) input)) ,
  (intArray.full depth n input)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= (Znth i input (0 : Int))) ” &&
  “ ((Znth i input (0 : Int)) <= 10000) ” &&
  “ ((0 : Int) < (i + 1)) ” &&
  “ ((Znth i input (0 : Int)) = (Znth ((i + 1) - 1) input (0 : Int))) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= (10000 * (i + 1))) ” &&
  “ (MinimumRoadDays ((@sublist Int) ((0 : Int)) ((i + 1)) (input)) answer) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) input) ”
  &&  (intArray.full depth n input)
) ∨
(
forall (input : (List Int)) (n : Int) (i : Int) (previous : Int) (answer : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) <= previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (i = (0 : Int))) (PreH10 : (previous = (0 : Int))) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer <= (10000 * i))) (PreH13 : (MinimumRoadDays ((@sublist Int) ((0 : Int)) (i) (input)) answer)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) input)) ,
  TT && emp 
|--
  “ (MinimumRoadDays ((@sublist Int) ((0 : Int)) (((0 : Int) + 1)) (input)) answer) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) input (0 : Int))) ”
  &&  emp
)

noncomputable def P5019_entail_wit_2_4_split_goal_1 : Prop :=
  forall (input : (List Int)) (n : Int) (i : Int) (previous : Int) (answer : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) <= previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (i = (0 : Int))) (PreH10 : (previous = (0 : Int))) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer <= (10000 * i))) (PreH13 : (MinimumRoadDays ((@sublist Int) ((0 : Int)) (i) (input)) answer)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) input)) ,
  (MinimumRoadDays ((@sublist Int) ((0 : Int)) (((0 : Int) + 1)) (input)) answer)

noncomputable def P5019_entail_wit_2_4_split_goal_2 : Prop :=
  forall (input : (List Int)) (n : Int) (i : Int) (previous : Int) (answer : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) <= previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (i = (0 : Int))) (PreH10 : (previous = (0 : Int))) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer <= (10000 * i))) (PreH13 : (MinimumRoadDays ((@sublist Int) ((0 : Int)) (i) (input)) answer)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) input)) ,
  ((0 : Int) <= (Znth (0 : Int) input (0 : Int)))

noncomputable def P5019_return_wit_1 : Prop :=
  (
forall (input : (List Int)) (depth : Int) (n : Int) (i : Int) (previous : Int) (answer : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= previous)) (PreH7 : (previous <= 10000)) (PreH8 : ((0 : Int) < i)) (PreH9 : (previous = (Znth (i - 1) input (0 : Int)))) (PreH10 : ((0 : Int) <= answer)) (PreH11 : (answer <= (10000 * i))) (PreH12 : (MinimumRoadDays ((@sublist Int) ((0 : Int)) (i) (input)) answer)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) input)) ,
  (intArray.full depth n input)
|--
  “ (MinimumRoadDays input answer) ”
  &&  (intArray.full depth n input)
) ∨
(
forall (input : (List Int)) (n : Int) (i : Int) (previous : Int) (answer : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= previous)) (PreH7 : (previous <= 10000)) (PreH8 : ((0 : Int) < i)) (PreH9 : (previous = (Znth (i - 1) input (0 : Int)))) (PreH10 : ((0 : Int) <= answer)) (PreH11 : (answer <= (10000 * i))) (PreH12 : (MinimumRoadDays ((@sublist Int) ((0 : Int)) (i) (input)) answer)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) input)) ,
  TT && emp 
|--
  “ (MinimumRoadDays input answer) ”
  &&  emp
)

noncomputable def P5019_return_wit_1_split_goal_1 : Prop :=
  forall (input : (List Int)) (n : Int) (i : Int) (previous : Int) (answer : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= previous)) (PreH7 : (previous <= 10000)) (PreH8 : ((0 : Int) < i)) (PreH9 : (previous = (Znth (i - 1) input (0 : Int)))) (PreH10 : ((0 : Int) <= answer)) (PreH11 : (answer <= (10000 * i))) (PreH12 : (MinimumRoadDays ((@sublist Int) ((0 : Int)) (i) (input)) answer)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) input)) ,
  (MinimumRoadDays input answer)

noncomputable def P5019_partial_solve_wit_1 : Prop :=
  forall (input : (List Int)) (depth : Int) (n : Int) (i : Int) (previous : Int) (answer : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= previous)) (PreH7 : (previous <= 10000)) (PreH8 : ((0 : Int) < i)) (PreH9 : (previous = (Znth (i - 1) input (0 : Int)))) (PreH10 : ((0 : Int) <= answer)) (PreH11 : (answer <= (10000 * i))) (PreH12 : (MinimumRoadDays ((@sublist Int) ((0 : Int)) (i) (input)) answer)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) input)) ,
  (intArray.full depth n input)
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= previous) ” &&
  “ (previous <= 10000) ” &&
  “ ((0 : Int) < i) ” &&
  “ (previous = (Znth (i - 1) input (0 : Int))) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= (10000 * i)) ” &&
  “ (MinimumRoadDays ((@sublist Int) ((0 : Int)) (i) (input)) answer) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) input) ”
  &&  (((depth + (i * sizeof(INT)))) # Int |-> ((Znth i input (0 : Int))))
  ** (intArray.missing_i depth i (0 : Int) n input)

noncomputable def P5019_partial_solve_wit_2 : Prop :=
  forall (input : (List Int)) (depth : Int) (n : Int) (i : Int) (previous : Int) (answer : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= previous)) (PreH7 : (previous <= 10000)) (PreH8 : (i = (0 : Int))) (PreH9 : (previous = (0 : Int))) (PreH10 : ((0 : Int) <= answer)) (PreH11 : (answer <= (10000 * i))) (PreH12 : (MinimumRoadDays ((@sublist Int) ((0 : Int)) (i) (input)) answer)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) input)) ,
  (intArray.full depth n input)
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= previous) ” &&
  “ (previous <= 10000) ” &&
  “ (i = (0 : Int)) ” &&
  “ (previous = (0 : Int)) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= (10000 * i)) ” &&
  “ (MinimumRoadDays ((@sublist Int) ((0 : Int)) (i) (input)) answer) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) input) ”
  &&  (((depth + (i * sizeof(INT)))) # Int |-> ((Znth i input (0 : Int))))
  ** (intArray.missing_i depth i (0 : Int) n input)


structure VC_Correct : Type where
  proof_of_P5019_safety_wit_1 : P5019_safety_wit_1
  proof_of_P5019_safety_wit_2 : P5019_safety_wit_2
  proof_of_P5019_safety_wit_3 : P5019_safety_wit_3
  proof_of_P5019_safety_wit_4 : P5019_safety_wit_4
  proof_of_P5019_safety_wit_6 : P5019_safety_wit_6
  proof_of_P5019_safety_wit_7 : P5019_safety_wit_7
  proof_of_P5019_safety_wit_8 : P5019_safety_wit_8
  proof_of_P5019_safety_wit_9 : P5019_safety_wit_9
  proof_of_P5019_safety_wit_10 : P5019_safety_wit_10
  proof_of_P5019_safety_wit_11 : P5019_safety_wit_11
  proof_of_P5019_safety_wit_12 : P5019_safety_wit_12
  proof_of_P5019_safety_wit_13 : P5019_safety_wit_13
  proof_of_P5019_safety_wit_14 : P5019_safety_wit_14
  proof_of_P5019_safety_wit_15 : P5019_safety_wit_15
  proof_of_P5019_safety_wit_16 : P5019_safety_wit_16
  proof_of_P5019_partial_solve_wit_1 : P5019_partial_solve_wit_1
  proof_of_P5019_partial_solve_wit_2 : P5019_partial_solve_wit_2
  proof_of_P5019_safety_wit_5 : P5019_safety_wit_5
  proof_of_P5019_entail_wit_1 : P5019_entail_wit_1
  proof_of_P5019_entail_wit_2_1 : P5019_entail_wit_2_1
  proof_of_P5019_entail_wit_2_2 : P5019_entail_wit_2_2
  proof_of_P5019_entail_wit_2_3 : P5019_entail_wit_2_3
  proof_of_P5019_entail_wit_2_4 : P5019_entail_wit_2_4
  proof_of_P5019_return_wit_1 : P5019_return_wit_1

end SimpleC.EE.LLM_bench.NOIP.y2018.P5019.P5019_goal
