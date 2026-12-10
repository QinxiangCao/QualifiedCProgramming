import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P024_1102C_doors_breaking_and_repairing_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P024_1102C_doors_breaking_and_repairing_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P024_1102C_doors_breaking_and_repairing_lib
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
  forall (durability : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) ,
forall (PreH1 : (x <= y)) (PreH2 : (1 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= y)) (PreH5 : (y <= 100000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i durability (0 : Int))) ∧ ((Znth i durability (0 : Int)) <= 100000)))) (PreH9 : (n = ((@Zlength Int) (durability)))) ,
  ((( &( "cnt" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** (intArray.full a n durability)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 : Prop :=
  forall (durability : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) ,
forall (PreH1 : (x <= y)) (PreH2 : (1 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= y)) (PreH5 : (y <= 100000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i durability (0 : Int))) ∧ ((Znth i durability (0 : Int)) <= 100000)))) (PreH9 : (n = ((@Zlength Int) (durability)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "cnt" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** (intArray.full a n durability)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 : Prop :=
  forall (durability : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : ((Znth i durability (0 : Int)) <= x)) (PreH2 : (i < n)) (PreH3 : (1 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= y)) (PreH6 : (y <= 100000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j durability (0 : Int))) ∧ ((Znth j durability (0 : Int)) <= 100000)))) (PreH10 : (n = ((@Zlength Int) (durability)))) (PreH11 : (x <= y)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt <= i)) (PreH16 : (cnt = (WeakDoorCount (x) (((@sublist Int) ((0 : Int)) (i) (durability)))))) ,
  (intArray.full a n durability)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
|--
  “ ((cnt + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (cnt + 1)) ”

noncomputable def solver_safety_wit_4 : Prop :=
  forall (durability : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : ((Znth i durability (0 : Int)) <= x)) (PreH2 : (i < n)) (PreH3 : (1 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= y)) (PreH6 : (y <= 100000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j durability (0 : Int))) ∧ ((Znth j durability (0 : Int)) <= 100000)))) (PreH10 : (n = ((@Zlength Int) (durability)))) (PreH11 : (x <= y)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt <= i)) (PreH16 : (cnt = (WeakDoorCount (x) (((@sublist Int) ((0 : Int)) (i) (durability)))))) ,
  (intArray.full a n durability)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_5 : Prop :=
  forall (durability : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= y)) (PreH5 : (y <= 100000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j durability (0 : Int))) ∧ ((Znth j durability (0 : Int)) <= 100000)))) (PreH9 : (n = ((@Zlength Int) (durability)))) (PreH10 : (x <= y)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= cnt)) (PreH14 : (cnt <= i)) (PreH15 : (cnt = (WeakDoorCount (x) (((@sublist Int) ((0 : Int)) (i) (durability)))))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (intArray.full a n durability)
|--
  “ (((cnt + 1) ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_6 : Prop :=
  forall (durability : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= y)) (PreH5 : (y <= 100000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j durability (0 : Int))) ∧ ((Znth j durability (0 : Int)) <= 100000)))) (PreH9 : (n = ((@Zlength Int) (durability)))) (PreH10 : (x <= y)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= cnt)) (PreH14 : (cnt <= i)) (PreH15 : (cnt = (WeakDoorCount (x) (((@sublist Int) ((0 : Int)) (i) (durability)))))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (intArray.full a n durability)
|--
  “ ((cnt + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (cnt + 1)) ”

noncomputable def solver_safety_wit_7 : Prop :=
  forall (durability : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= y)) (PreH5 : (y <= 100000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j durability (0 : Int))) ∧ ((Znth j durability (0 : Int)) <= 100000)))) (PreH9 : (n = ((@Zlength Int) (durability)))) (PreH10 : (x <= y)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= cnt)) (PreH14 : (cnt <= i)) (PreH15 : (cnt = (WeakDoorCount (x) (((@sublist Int) ((0 : Int)) (i) (durability)))))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (intArray.full a n durability)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_8 : Prop :=
  forall (durability : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= y)) (PreH5 : (y <= 100000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j durability (0 : Int))) ∧ ((Znth j durability (0 : Int)) <= 100000)))) (PreH9 : (n = ((@Zlength Int) (durability)))) (PreH10 : (x <= y)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= cnt)) (PreH14 : (cnt <= i)) (PreH15 : (cnt = (WeakDoorCount (x) (((@sublist Int) ((0 : Int)) (i) (durability)))))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (intArray.full a n durability)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_9 : Prop :=
  forall (durability : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : ((Znth i durability (0 : Int)) <= x)) (PreH2 : (i < n)) (PreH3 : (1 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= y)) (PreH6 : (y <= 100000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j durability (0 : Int))) ∧ ((Znth j durability (0 : Int)) <= 100000)))) (PreH10 : (n = ((@Zlength Int) (durability)))) (PreH11 : (x <= y)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt <= i)) (PreH16 : (cnt = (WeakDoorCount (x) (((@sublist Int) ((0 : Int)) (i) (durability)))))) ,
  (intArray.full a n durability)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cnt" ) )) # Int |-> ((cnt + 1)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_10 : Prop :=
  forall (durability : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : ((Znth i durability (0 : Int)) <= x)) (PreH2 : (i < n)) (PreH3 : (1 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= y)) (PreH6 : (y <= 100000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j durability (0 : Int))) ∧ ((Znth j durability (0 : Int)) <= 100000)))) (PreH10 : (n = ((@Zlength Int) (durability)))) (PreH11 : (x <= y)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt <= i)) (PreH16 : (cnt = (WeakDoorCount (x) (((@sublist Int) ((0 : Int)) (i) (durability)))))) ,
  (intArray.full a n durability)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cnt" ) )) # Int |-> ((cnt + 1)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_11 : Prop :=
  forall (durability : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : ((Znth i durability (0 : Int)) > x)) (PreH2 : (i < n)) (PreH3 : (1 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= y)) (PreH6 : (y <= 100000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j durability (0 : Int))) ∧ ((Znth j durability (0 : Int)) <= 100000)))) (PreH10 : (n = ((@Zlength Int) (durability)))) (PreH11 : (x <= y)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt <= i)) (PreH16 : (cnt = (WeakDoorCount (x) (((@sublist Int) ((0 : Int)) (i) (durability)))))) ,
  (intArray.full a n durability)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_12 : Prop :=
  forall (durability : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : ((Znth i durability (0 : Int)) > x)) (PreH2 : (i < n)) (PreH3 : (1 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= y)) (PreH6 : (y <= 100000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j durability (0 : Int))) ∧ ((Znth j durability (0 : Int)) <= 100000)))) (PreH10 : (n = ((@Zlength Int) (durability)))) (PreH11 : (x <= y)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt <= i)) (PreH16 : (cnt = (WeakDoorCount (x) (((@sublist Int) ((0 : Int)) (i) (durability)))))) ,
  (intArray.full a n durability)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 : Prop :=
  (
forall (durability : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) ,
forall (PreH1 : (x <= y)) (PreH2 : (1 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= y)) (PreH5 : (y <= 100000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i durability (0 : Int))) ∧ ((Znth i durability (0 : Int)) <= 100000)))) (PreH9 : (n = ((@Zlength Int) (durability)))) ,
  (intArray.full a n durability)
|--
  “ (1 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= y) ” &&
  “ (y <= 100000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j durability (0 : Int))) ∧ ((Znth j durability (0 : Int)) <= 100000))) ” &&
  “ (n = ((@Zlength Int) (durability))) ” &&
  “ (x <= y) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) = (WeakDoorCount (x) (((@sublist Int) ((0 : Int)) ((0 : Int)) (durability))))) ”
  &&  (intArray.full a n durability)
) ∨
(
forall (durability : (List Int)) (n : Int) (x : Int) (y : Int) ,
forall (PreH1 : (x <= y)) (PreH2 : (1 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= y)) (PreH5 : (y <= 100000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i durability (0 : Int))) ∧ ((Znth i durability (0 : Int)) <= 100000)))) (PreH9 : (n = ((@Zlength Int) (durability)))) ,
  TT && emp 
|--
  “ ((0 : Int) = (WeakDoorCount (x) (((@sublist Int) ((0 : Int)) ((0 : Int)) (durability))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 : Prop :=
  forall (durability : (List Int)) (n : Int) (x : Int) (y : Int) ,
forall (PreH1 : (x <= y)) (PreH2 : (1 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= y)) (PreH5 : (y <= 100000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i durability (0 : Int))) ∧ ((Znth i durability (0 : Int)) <= 100000)))) (PreH9 : (n = ((@Zlength Int) (durability)))) ,
  ((0 : Int) = (WeakDoorCount (x) (((@sublist Int) ((0 : Int)) ((0 : Int)) (durability)))))

noncomputable def solver_entail_wit_2_1 : Prop :=
  (
forall (durability : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : ((Znth i durability (0 : Int)) <= x)) (PreH2 : (i < n)) (PreH3 : (1 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= y)) (PreH6 : (y <= 100000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j durability (0 : Int))) ∧ ((Znth j durability (0 : Int)) <= 100000)))) (PreH10 : (n = ((@Zlength Int) (durability)))) (PreH11 : (x <= y)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt <= i)) (PreH16 : (cnt = (WeakDoorCount (x) (((@sublist Int) ((0 : Int)) (i) (durability)))))) ,
  (intArray.full a n durability)
|--
  “ (1 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= y) ” &&
  “ (y <= 100000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j durability (0 : Int))) ∧ ((Znth j durability (0 : Int)) <= 100000))) ” &&
  “ (n = ((@Zlength Int) (durability))) ” &&
  “ (x <= y) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= (cnt + 1)) ” &&
  “ ((cnt + 1) <= (i + 1)) ” &&
  “ ((cnt + 1) = (WeakDoorCount (x) (((@sublist Int) ((0 : Int)) ((i + 1)) (durability))))) ”
  &&  (intArray.full a n durability)
) ∨
(
forall (durability : (List Int)) (n : Int) (x : Int) (y : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : ((Znth i durability (0 : Int)) <= x)) (PreH2 : (i < n)) (PreH3 : (1 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= y)) (PreH6 : (y <= 100000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j durability (0 : Int))) ∧ ((Znth j durability (0 : Int)) <= 100000)))) (PreH10 : (n = ((@Zlength Int) (durability)))) (PreH11 : (x <= y)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt <= i)) (PreH16 : (cnt = (WeakDoorCount (x) (((@sublist Int) ((0 : Int)) (i) (durability)))))) ,
  TT && emp 
|--
  “ ((cnt + 1) = (WeakDoorCount (x) (((@sublist Int) ((0 : Int)) ((i + 1)) (durability))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_1_split_goal_1 : Prop :=
  forall (durability : (List Int)) (n : Int) (x : Int) (y : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : ((Znth i durability (0 : Int)) <= x)) (PreH2 : (i < n)) (PreH3 : (1 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= y)) (PreH6 : (y <= 100000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j durability (0 : Int))) ∧ ((Znth j durability (0 : Int)) <= 100000)))) (PreH10 : (n = ((@Zlength Int) (durability)))) (PreH11 : (x <= y)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt <= i)) (PreH16 : (cnt = (WeakDoorCount (x) (((@sublist Int) ((0 : Int)) (i) (durability)))))) ,
  ((cnt + 1) = (WeakDoorCount (x) (((@sublist Int) ((0 : Int)) ((i + 1)) (durability)))))

noncomputable def solver_entail_wit_2_2 : Prop :=
  (
forall (durability : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : ((Znth i durability (0 : Int)) > x)) (PreH2 : (i < n)) (PreH3 : (1 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= y)) (PreH6 : (y <= 100000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j durability (0 : Int))) ∧ ((Znth j durability (0 : Int)) <= 100000)))) (PreH10 : (n = ((@Zlength Int) (durability)))) (PreH11 : (x <= y)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt <= i)) (PreH16 : (cnt = (WeakDoorCount (x) (((@sublist Int) ((0 : Int)) (i) (durability)))))) ,
  (intArray.full a n durability)
|--
  “ (1 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= y) ” &&
  “ (y <= 100000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j durability (0 : Int))) ∧ ((Znth j durability (0 : Int)) <= 100000))) ” &&
  “ (n = ((@Zlength Int) (durability))) ” &&
  “ (x <= y) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= (i + 1)) ” &&
  “ (cnt = (WeakDoorCount (x) (((@sublist Int) ((0 : Int)) ((i + 1)) (durability))))) ”
  &&  (intArray.full a n durability)
) ∨
(
forall (durability : (List Int)) (n : Int) (x : Int) (y : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : ((Znth i durability (0 : Int)) > x)) (PreH2 : (i < n)) (PreH3 : (1 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= y)) (PreH6 : (y <= 100000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j durability (0 : Int))) ∧ ((Znth j durability (0 : Int)) <= 100000)))) (PreH10 : (n = ((@Zlength Int) (durability)))) (PreH11 : (x <= y)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt <= i)) (PreH16 : (cnt = (WeakDoorCount (x) (((@sublist Int) ((0 : Int)) (i) (durability)))))) ,
  TT && emp 
|--
  “ (cnt = (WeakDoorCount (x) (((@sublist Int) ((0 : Int)) ((i + 1)) (durability))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_2_split_goal_1 : Prop :=
  forall (durability : (List Int)) (n : Int) (x : Int) (y : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : ((Znth i durability (0 : Int)) > x)) (PreH2 : (i < n)) (PreH3 : (1 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= y)) (PreH6 : (y <= 100000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j durability (0 : Int))) ∧ ((Znth j durability (0 : Int)) <= 100000)))) (PreH10 : (n = ((@Zlength Int) (durability)))) (PreH11 : (x <= y)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt <= i)) (PreH16 : (cnt = (WeakDoorCount (x) (((@sublist Int) ((0 : Int)) (i) (durability)))))) ,
  (cnt = (WeakDoorCount (x) (((@sublist Int) ((0 : Int)) ((i + 1)) (durability)))))

noncomputable def solver_return_wit_1 : Prop :=
  (
forall (durability : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= y)) (PreH5 : (y <= 100000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j durability (0 : Int))) ∧ ((Znth j durability (0 : Int)) <= 100000)))) (PreH9 : (n = ((@Zlength Int) (durability)))) (PreH10 : (x <= y)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= cnt)) (PreH14 : (cnt <= i)) (PreH15 : (cnt = (WeakDoorCount (x) (((@sublist Int) ((0 : Int)) (i) (durability)))))) ,
  (intArray.full a n durability)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P024_1102C_doors_breaking_and_repairing_lib.Spec  x y durability (Z.quot (cnt + 1) 2)) ”
  &&  (intArray.full a n durability)
) ∨
(
forall (durability : (List Int)) (n : Int) (x : Int) (y : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= y)) (PreH5 : (y <= 100000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j durability (0 : Int))) ∧ ((Znth j durability (0 : Int)) <= 100000)))) (PreH9 : (n = ((@Zlength Int) (durability)))) (PreH10 : (x <= y)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= cnt)) (PreH14 : (cnt <= i)) (PreH15 : (cnt = (WeakDoorCount (x) (((@sublist Int) ((0 : Int)) (i) (durability)))))) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P024_1102C_doors_breaking_and_repairing_lib.Spec  x y durability (Z.quot (cnt + 1) 2)) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 : Prop :=
  forall (durability : (List Int)) (n : Int) (x : Int) (y : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= y)) (PreH5 : (y <= 100000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j durability (0 : Int))) ∧ ((Znth j durability (0 : Int)) <= 100000)))) (PreH9 : (n = ((@Zlength Int) (durability)))) (PreH10 : (x <= y)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= cnt)) (PreH14 : (cnt <= i)) (PreH15 : (cnt = (WeakDoorCount (x) (((@sublist Int) ((0 : Int)) (i) (durability)))))) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P024_1102C_doors_breaking_and_repairing_lib.Spec  x y durability (Z.quot (cnt + 1) 2))

noncomputable def solver_return_wit_2 : Prop :=
  (
forall (durability : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) ,
forall (PreH1 : (x > y)) (PreH2 : (1 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= y)) (PreH5 : (y <= 100000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i durability (0 : Int))) ∧ ((Znth i durability (0 : Int)) <= 100000)))) (PreH9 : (n = ((@Zlength Int) (durability)))) ,
  (intArray.full a n durability)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P024_1102C_doors_breaking_and_repairing_lib.Spec  x y durability n) ”
  &&  (intArray.full a n durability)
) ∨
(
forall (durability : (List Int)) (n : Int) (x : Int) (y : Int) ,
forall (PreH1 : (x > y)) (PreH2 : (1 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= y)) (PreH5 : (y <= 100000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i durability (0 : Int))) ∧ ((Znth i durability (0 : Int)) <= 100000)))) (PreH9 : (n = ((@Zlength Int) (durability)))) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P024_1102C_doors_breaking_and_repairing_lib.Spec  x y durability n) ”
  &&  emp
)

noncomputable def solver_return_wit_2_split_goal_1 : Prop :=
  forall (durability : (List Int)) (n : Int) (x : Int) (y : Int) ,
forall (PreH1 : (x > y)) (PreH2 : (1 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= y)) (PreH5 : (y <= 100000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i durability (0 : Int))) ∧ ((Znth i durability (0 : Int)) <= 100000)))) (PreH9 : (n = ((@Zlength Int) (durability)))) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P024_1102C_doors_breaking_and_repairing_lib.Spec  x y durability n)

noncomputable def solver_partial_solve_wit_1 : Prop :=
  forall (durability : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= y)) (PreH5 : (y <= 100000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j durability (0 : Int))) ∧ ((Znth j durability (0 : Int)) <= 100000)))) (PreH9 : (n = ((@Zlength Int) (durability)))) (PreH10 : (x <= y)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= cnt)) (PreH14 : (cnt <= i)) (PreH15 : (cnt = (WeakDoorCount (x) (((@sublist Int) ((0 : Int)) (i) (durability)))))) ,
  (intArray.full a n durability)
|--
  “ (i < n) ” &&
  “ (1 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= y) ” &&
  “ (y <= 100000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j durability (0 : Int))) ∧ ((Znth j durability (0 : Int)) <= 100000))) ” &&
  “ (n = ((@Zlength Int) (durability))) ” &&
  “ (x <= y) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= i) ” &&
  “ (cnt = (WeakDoorCount (x) (((@sublist Int) ((0 : Int)) (i) (durability))))) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i durability (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n durability)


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
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1
  proof_of_solver_entail_wit_1 : solver_entail_wit_1
  proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1
  proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2
  proof_of_solver_return_wit_1 : solver_return_wit_1
  proof_of_solver_return_wit_2 : solver_return_wit_2

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P024_1102C_doors_breaking_and_repairing_goal
