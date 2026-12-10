import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P015_435A_queue_on_bus_stop_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P015_435A_queue_on_bus_stop_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P015_435A_queue_on_bus_stop_lib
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
  forall (groups_data : (List Int)) (groups : Int) (n : Int) (capacity : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (groups_data)))) (PreH2 : (((@Zlength Int) (groups_data)) <= 100)) (PreH3 : (1 <= capacity)) (PreH4 : (capacity <= 100)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (groups_data)))) -> ((1 <= (Znth i groups_data (0 : Int))) ∧ ((Znth i groups_data (0 : Int)) <= capacity)))) (PreH6 : (n = ((@Zlength Int) (groups_data)))) ,
  ((( &( "used" ) )) # Int |->_)
  ** ((( &( "buses" ) )) # Int |-> (1))
  ** ((( &( "groups" ) )) # Ptr |-> (groups))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intArray.full groups n groups_data)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 : Prop :=
  forall (groups_data : (List Int)) (groups : Int) (n : Int) (capacity : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (groups_data)))) (PreH2 : (((@Zlength Int) (groups_data)) <= 100)) (PreH3 : (1 <= capacity)) (PreH4 : (capacity <= 100)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (groups_data)))) -> ((1 <= (Znth i groups_data (0 : Int))) ∧ ((Znth i groups_data (0 : Int)) <= capacity)))) (PreH6 : (n = ((@Zlength Int) (groups_data)))) ,
  ((( &( "buses" ) )) # Int |->_)
  ** ((( &( "groups" ) )) # Ptr |-> (groups))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intArray.full groups n groups_data)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_3 : Prop :=
  forall (groups_data : (List Int)) (groups : Int) (n : Int) (capacity : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (groups_data)))) (PreH2 : (((@Zlength Int) (groups_data)) <= 100)) (PreH3 : (1 <= capacity)) (PreH4 : (capacity <= 100)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (groups_data)))) -> ((1 <= (Znth i groups_data (0 : Int))) ∧ ((Znth i groups_data (0 : Int)) <= capacity)))) (PreH6 : (n = ((@Zlength Int) (groups_data)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "used" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "buses" ) )) # Int |-> (1))
  ** ((( &( "groups" ) )) # Ptr |-> (groups))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intArray.full groups n groups_data)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_4 : Prop :=
  forall (groups_data : (List Int)) (groups : Int) (n : Int) (capacity : Int) (i : Int) (buses : Int) (used : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= ((@Zlength Int) (groups_data)))) (PreH3 : (((@Zlength Int) (groups_data)) <= 100)) (PreH4 : (1 <= capacity)) (PreH5 : (capacity <= 100)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (groups_data)))) -> ((1 <= (Znth k groups_data (0 : Int))) ∧ ((Znth k groups_data (0 : Int)) <= capacity)))) (PreH7 : (n = ((@Zlength Int) (groups_data)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= buses)) (PreH11 : (buses <= (i + 1))) (PreH12 : ((0 : Int) <= used)) (PreH13 : (used <= capacity)) (PreH14 : (GreedyPrefixState ((@sublist Int) ((0 : Int)) (i) (groups_data)) capacity buses used)) ,
  (intArray.full groups n groups_data)
  ** ((( &( "groups" ) )) # Ptr |-> (groups))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "buses" ) )) # Int |-> (buses))
  ** ((( &( "used" ) )) # Int |-> (used))
|--
  “ ((used + (Znth i groups_data (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (used + (Znth i groups_data (0 : Int)))) ”

noncomputable def solver_safety_wit_5 : Prop :=
  forall (groups_data : (List Int)) (groups : Int) (n : Int) (capacity : Int) (i : Int) (buses : Int) (used : Int) ,
forall (PreH1 : ((used + (Znth i groups_data (0 : Int))) > capacity)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Int) (groups_data)))) (PreH4 : (((@Zlength Int) (groups_data)) <= 100)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (groups_data)))) -> ((1 <= (Znth k groups_data (0 : Int))) ∧ ((Znth k groups_data (0 : Int)) <= capacity)))) (PreH8 : (n = ((@Zlength Int) (groups_data)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= buses)) (PreH12 : (buses <= (i + 1))) (PreH13 : ((0 : Int) <= used)) (PreH14 : (used <= capacity)) (PreH15 : (GreedyPrefixState ((@sublist Int) ((0 : Int)) (i) (groups_data)) capacity buses used)) ,
  (intArray.full groups n groups_data)
  ** ((( &( "groups" ) )) # Ptr |-> (groups))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "buses" ) )) # Int |-> (buses))
  ** ((( &( "used" ) )) # Int |-> (used))
|--
  “ ((buses + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (buses + 1)) ”

noncomputable def solver_safety_wit_6 : Prop :=
  forall (groups_data : (List Int)) (groups : Int) (n : Int) (capacity : Int) (i : Int) (buses : Int) (used : Int) ,
forall (PreH1 : ((used + (Znth i groups_data (0 : Int))) > capacity)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Int) (groups_data)))) (PreH4 : (((@Zlength Int) (groups_data)) <= 100)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (groups_data)))) -> ((1 <= (Znth k groups_data (0 : Int))) ∧ ((Znth k groups_data (0 : Int)) <= capacity)))) (PreH8 : (n = ((@Zlength Int) (groups_data)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= buses)) (PreH12 : (buses <= (i + 1))) (PreH13 : ((0 : Int) <= used)) (PreH14 : (used <= capacity)) (PreH15 : (GreedyPrefixState ((@sublist Int) ((0 : Int)) (i) (groups_data)) capacity buses used)) ,
  (intArray.full groups n groups_data)
  ** ((( &( "groups" ) )) # Ptr |-> (groups))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "buses" ) )) # Int |-> (buses))
  ** ((( &( "used" ) )) # Int |-> (used))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_7 : Prop :=
  forall (groups_data : (List Int)) (groups : Int) (n : Int) (capacity : Int) (i : Int) (buses : Int) (used : Int) ,
forall (PreH1 : ((used + (Znth i groups_data (0 : Int))) > capacity)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Int) (groups_data)))) (PreH4 : (((@Zlength Int) (groups_data)) <= 100)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (groups_data)))) -> ((1 <= (Znth k groups_data (0 : Int))) ∧ ((Znth k groups_data (0 : Int)) <= capacity)))) (PreH8 : (n = ((@Zlength Int) (groups_data)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= buses)) (PreH12 : (buses <= (i + 1))) (PreH13 : ((0 : Int) <= used)) (PreH14 : (used <= capacity)) (PreH15 : (GreedyPrefixState ((@sublist Int) ((0 : Int)) (i) (groups_data)) capacity buses used)) ,
  (intArray.full groups n groups_data)
  ** ((( &( "groups" ) )) # Ptr |-> (groups))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "buses" ) )) # Int |-> ((buses + 1)))
  ** ((( &( "used" ) )) # Int |-> (used))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_8 : Prop :=
  forall (groups_data : (List Int)) (groups : Int) (n : Int) (capacity : Int) (i : Int) (buses : Int) (used : Int) ,
forall (PreH1 : ((used + (Znth i groups_data (0 : Int))) > capacity)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Int) (groups_data)))) (PreH4 : (((@Zlength Int) (groups_data)) <= 100)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (groups_data)))) -> ((1 <= (Znth k groups_data (0 : Int))) ∧ ((Znth k groups_data (0 : Int)) <= capacity)))) (PreH8 : (n = ((@Zlength Int) (groups_data)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= buses)) (PreH12 : (buses <= (i + 1))) (PreH13 : ((0 : Int) <= used)) (PreH14 : (used <= capacity)) (PreH15 : (GreedyPrefixState ((@sublist Int) ((0 : Int)) (i) (groups_data)) capacity buses used)) ,
  (intArray.full groups n groups_data)
  ** ((( &( "groups" ) )) # Ptr |-> (groups))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "buses" ) )) # Int |-> ((buses + 1)))
  ** ((( &( "used" ) )) # Int |-> ((0 : Int)))
|--
  “ (((0 : Int) + (Znth i groups_data (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((0 : Int) + (Znth i groups_data (0 : Int)))) ”

noncomputable def solver_safety_wit_9 : Prop :=
  forall (groups_data : (List Int)) (groups : Int) (n : Int) (capacity : Int) (i : Int) (buses : Int) (used : Int) ,
forall (PreH1 : ((used + (Znth i groups_data (0 : Int))) <= capacity)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Int) (groups_data)))) (PreH4 : (((@Zlength Int) (groups_data)) <= 100)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (groups_data)))) -> ((1 <= (Znth k groups_data (0 : Int))) ∧ ((Znth k groups_data (0 : Int)) <= capacity)))) (PreH8 : (n = ((@Zlength Int) (groups_data)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= buses)) (PreH12 : (buses <= (i + 1))) (PreH13 : ((0 : Int) <= used)) (PreH14 : (used <= capacity)) (PreH15 : (GreedyPrefixState ((@sublist Int) ((0 : Int)) (i) (groups_data)) capacity buses used)) ,
  (intArray.full groups n groups_data)
  ** ((( &( "groups" ) )) # Ptr |-> (groups))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "buses" ) )) # Int |-> (buses))
  ** ((( &( "used" ) )) # Int |-> (used))
|--
  “ ((used + (Znth i groups_data (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (used + (Znth i groups_data (0 : Int)))) ”

noncomputable def solver_safety_wit_10 : Prop :=
  forall (groups_data : (List Int)) (groups : Int) (n : Int) (capacity : Int) (i : Int) (buses : Int) (used : Int) ,
forall (PreH1 : ((used + (Znth i groups_data (0 : Int))) > capacity)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Int) (groups_data)))) (PreH4 : (((@Zlength Int) (groups_data)) <= 100)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (groups_data)))) -> ((1 <= (Znth k groups_data (0 : Int))) ∧ ((Znth k groups_data (0 : Int)) <= capacity)))) (PreH8 : (n = ((@Zlength Int) (groups_data)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= buses)) (PreH12 : (buses <= (i + 1))) (PreH13 : ((0 : Int) <= used)) (PreH14 : (used <= capacity)) (PreH15 : (GreedyPrefixState ((@sublist Int) ((0 : Int)) (i) (groups_data)) capacity buses used)) ,
  (intArray.full groups n groups_data)
  ** ((( &( "groups" ) )) # Ptr |-> (groups))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "buses" ) )) # Int |-> ((buses + 1)))
  ** ((( &( "used" ) )) # Int |-> (((0 : Int) + (Znth i groups_data (0 : Int)))))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_11 : Prop :=
  forall (groups_data : (List Int)) (groups : Int) (n : Int) (capacity : Int) (i : Int) (buses : Int) (used : Int) ,
forall (PreH1 : ((used + (Znth i groups_data (0 : Int))) > capacity)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Int) (groups_data)))) (PreH4 : (((@Zlength Int) (groups_data)) <= 100)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (groups_data)))) -> ((1 <= (Znth k groups_data (0 : Int))) ∧ ((Znth k groups_data (0 : Int)) <= capacity)))) (PreH8 : (n = ((@Zlength Int) (groups_data)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= buses)) (PreH12 : (buses <= (i + 1))) (PreH13 : ((0 : Int) <= used)) (PreH14 : (used <= capacity)) (PreH15 : (GreedyPrefixState ((@sublist Int) ((0 : Int)) (i) (groups_data)) capacity buses used)) ,
  (intArray.full groups n groups_data)
  ** ((( &( "groups" ) )) # Ptr |-> (groups))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "buses" ) )) # Int |-> ((buses + 1)))
  ** ((( &( "used" ) )) # Int |-> (((0 : Int) + (Znth i groups_data (0 : Int)))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_12 : Prop :=
  forall (groups_data : (List Int)) (groups : Int) (n : Int) (capacity : Int) (i : Int) (buses : Int) (used : Int) ,
forall (PreH1 : ((used + (Znth i groups_data (0 : Int))) <= capacity)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Int) (groups_data)))) (PreH4 : (((@Zlength Int) (groups_data)) <= 100)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (groups_data)))) -> ((1 <= (Znth k groups_data (0 : Int))) ∧ ((Znth k groups_data (0 : Int)) <= capacity)))) (PreH8 : (n = ((@Zlength Int) (groups_data)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= buses)) (PreH12 : (buses <= (i + 1))) (PreH13 : ((0 : Int) <= used)) (PreH14 : (used <= capacity)) (PreH15 : (GreedyPrefixState ((@sublist Int) ((0 : Int)) (i) (groups_data)) capacity buses used)) ,
  (intArray.full groups n groups_data)
  ** ((( &( "groups" ) )) # Ptr |-> (groups))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "buses" ) )) # Int |-> (buses))
  ** ((( &( "used" ) )) # Int |-> ((used + (Znth i groups_data (0 : Int)))))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_13 : Prop :=
  forall (groups_data : (List Int)) (groups : Int) (n : Int) (capacity : Int) (i : Int) (buses : Int) (used : Int) ,
forall (PreH1 : ((used + (Znth i groups_data (0 : Int))) <= capacity)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Int) (groups_data)))) (PreH4 : (((@Zlength Int) (groups_data)) <= 100)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (groups_data)))) -> ((1 <= (Znth k groups_data (0 : Int))) ∧ ((Znth k groups_data (0 : Int)) <= capacity)))) (PreH8 : (n = ((@Zlength Int) (groups_data)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= buses)) (PreH12 : (buses <= (i + 1))) (PreH13 : ((0 : Int) <= used)) (PreH14 : (used <= capacity)) (PreH15 : (GreedyPrefixState ((@sublist Int) ((0 : Int)) (i) (groups_data)) capacity buses used)) ,
  (intArray.full groups n groups_data)
  ** ((( &( "groups" ) )) # Ptr |-> (groups))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "buses" ) )) # Int |-> (buses))
  ** ((( &( "used" ) )) # Int |-> ((used + (Znth i groups_data (0 : Int)))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 : Prop :=
  (
forall (groups_data : (List Int)) (groups : Int) (n : Int) (capacity : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (groups_data)))) (PreH2 : (((@Zlength Int) (groups_data)) <= 100)) (PreH3 : (1 <= capacity)) (PreH4 : (capacity <= 100)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (groups_data)))) -> ((1 <= (Znth i groups_data (0 : Int))) ∧ ((Znth i groups_data (0 : Int)) <= capacity)))) (PreH6 : (n = ((@Zlength Int) (groups_data)))) ,
  (intArray.full groups n groups_data)
|--
  “ (1 <= ((@Zlength Int) (groups_data))) ” &&
  “ (((@Zlength Int) (groups_data)) <= 100) ” &&
  “ (1 <= capacity) ” &&
  “ (capacity <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (groups_data)))) -> ((1 <= (Znth k groups_data (0 : Int))) ∧ ((Znth k groups_data (0 : Int)) <= capacity))) ” &&
  “ (n = ((@Zlength Int) (groups_data))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= ((0 : Int) + 1)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (GreedyPrefixState ((@sublist Int) ((0 : Int)) ((0 : Int)) (groups_data)) capacity 1 (0 : Int)) ”
  &&  (intArray.full groups n groups_data)
) ∨
(
forall (groups_data : (List Int)) (n : Int) (capacity : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (groups_data)))) (PreH2 : (((@Zlength Int) (groups_data)) <= 100)) (PreH3 : (1 <= capacity)) (PreH4 : (capacity <= 100)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (groups_data)))) -> ((1 <= (Znth i groups_data (0 : Int))) ∧ ((Znth i groups_data (0 : Int)) <= capacity)))) (PreH6 : (n = ((@Zlength Int) (groups_data)))) ,
  TT && emp 
|--
  “ (GreedyPrefixState ((@sublist Int) ((0 : Int)) ((0 : Int)) (groups_data)) capacity 1 (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 : Prop :=
  forall (groups_data : (List Int)) (n : Int) (capacity : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (groups_data)))) (PreH2 : (((@Zlength Int) (groups_data)) <= 100)) (PreH3 : (1 <= capacity)) (PreH4 : (capacity <= 100)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (groups_data)))) -> ((1 <= (Znth i groups_data (0 : Int))) ∧ ((Znth i groups_data (0 : Int)) <= capacity)))) (PreH6 : (n = ((@Zlength Int) (groups_data)))) ,
  (GreedyPrefixState ((@sublist Int) ((0 : Int)) ((0 : Int)) (groups_data)) capacity 1 (0 : Int))

noncomputable def solver_entail_wit_2_1 : Prop :=
  (
forall (groups_data : (List Int)) (groups : Int) (n : Int) (capacity : Int) (i : Int) (buses : Int) (used : Int) ,
forall (PreH1 : ((used + (Znth i groups_data (0 : Int))) > capacity)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Int) (groups_data)))) (PreH4 : (((@Zlength Int) (groups_data)) <= 100)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (groups_data)))) -> ((1 <= (Znth k groups_data (0 : Int))) ∧ ((Znth k groups_data (0 : Int)) <= capacity)))) (PreH8 : (n = ((@Zlength Int) (groups_data)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= buses)) (PreH12 : (buses <= (i + 1))) (PreH13 : ((0 : Int) <= used)) (PreH14 : (used <= capacity)) (PreH15 : (GreedyPrefixState ((@sublist Int) ((0 : Int)) (i) (groups_data)) capacity buses used)) ,
  (intArray.full groups n groups_data)
|--
  “ (1 <= ((@Zlength Int) (groups_data))) ” &&
  “ (((@Zlength Int) (groups_data)) <= 100) ” &&
  “ (1 <= capacity) ” &&
  “ (capacity <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (groups_data)))) -> ((1 <= (Znth k groups_data (0 : Int))) ∧ ((Znth k groups_data (0 : Int)) <= capacity))) ” &&
  “ (n = ((@Zlength Int) (groups_data))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (1 <= (buses + 1)) ” &&
  “ ((buses + 1) <= ((i + 1) + 1)) ” &&
  “ ((0 : Int) <= ((0 : Int) + (Znth i groups_data (0 : Int)))) ” &&
  “ (((0 : Int) + (Znth i groups_data (0 : Int))) <= capacity) ” &&
  “ (GreedyPrefixState ((@sublist Int) ((0 : Int)) ((i + 1)) (groups_data)) capacity (buses + 1) ((0 : Int) + (Znth i groups_data (0 : Int)))) ”
  &&  (intArray.full groups n groups_data)
) ∨
(
forall (groups_data : (List Int)) (n : Int) (capacity : Int) (i : Int) (buses : Int) (used : Int) ,
forall (PreH1 : ((used + (Znth i groups_data (0 : Int))) > capacity)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Int) (groups_data)))) (PreH4 : (((@Zlength Int) (groups_data)) <= 100)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (groups_data)))) -> ((1 <= (Znth k groups_data (0 : Int))) ∧ ((Znth k groups_data (0 : Int)) <= capacity)))) (PreH8 : (n = ((@Zlength Int) (groups_data)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= buses)) (PreH12 : (buses <= (i + 1))) (PreH13 : ((0 : Int) <= used)) (PreH14 : (used <= capacity)) (PreH15 : (GreedyPrefixState ((@sublist Int) ((0 : Int)) (i) (groups_data)) capacity buses used)) ,
  TT && emp 
|--
  “ (GreedyPrefixState ((@sublist Int) ((0 : Int)) ((i + 1)) (groups_data)) capacity (buses + 1) ((0 : Int) + (Znth i groups_data (0 : Int)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_1_split_goal_1 : Prop :=
  forall (groups_data : (List Int)) (n : Int) (capacity : Int) (i : Int) (buses : Int) (used : Int) ,
forall (PreH1 : ((used + (Znth i groups_data (0 : Int))) > capacity)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Int) (groups_data)))) (PreH4 : (((@Zlength Int) (groups_data)) <= 100)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (groups_data)))) -> ((1 <= (Znth k groups_data (0 : Int))) ∧ ((Znth k groups_data (0 : Int)) <= capacity)))) (PreH8 : (n = ((@Zlength Int) (groups_data)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= buses)) (PreH12 : (buses <= (i + 1))) (PreH13 : ((0 : Int) <= used)) (PreH14 : (used <= capacity)) (PreH15 : (GreedyPrefixState ((@sublist Int) ((0 : Int)) (i) (groups_data)) capacity buses used)) ,
  (GreedyPrefixState ((@sublist Int) ((0 : Int)) ((i + 1)) (groups_data)) capacity (buses + 1) ((0 : Int) + (Znth i groups_data (0 : Int))))

noncomputable def solver_entail_wit_2_2 : Prop :=
  (
forall (groups_data : (List Int)) (groups : Int) (n : Int) (capacity : Int) (i : Int) (buses : Int) (used : Int) ,
forall (PreH1 : ((used + (Znth i groups_data (0 : Int))) <= capacity)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Int) (groups_data)))) (PreH4 : (((@Zlength Int) (groups_data)) <= 100)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (groups_data)))) -> ((1 <= (Znth k groups_data (0 : Int))) ∧ ((Znth k groups_data (0 : Int)) <= capacity)))) (PreH8 : (n = ((@Zlength Int) (groups_data)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= buses)) (PreH12 : (buses <= (i + 1))) (PreH13 : ((0 : Int) <= used)) (PreH14 : (used <= capacity)) (PreH15 : (GreedyPrefixState ((@sublist Int) ((0 : Int)) (i) (groups_data)) capacity buses used)) ,
  (intArray.full groups n groups_data)
|--
  “ (1 <= ((@Zlength Int) (groups_data))) ” &&
  “ (((@Zlength Int) (groups_data)) <= 100) ” &&
  “ (1 <= capacity) ” &&
  “ (capacity <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (groups_data)))) -> ((1 <= (Znth k groups_data (0 : Int))) ∧ ((Znth k groups_data (0 : Int)) <= capacity))) ” &&
  “ (n = ((@Zlength Int) (groups_data))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (1 <= buses) ” &&
  “ (buses <= ((i + 1) + 1)) ” &&
  “ ((0 : Int) <= (used + (Znth i groups_data (0 : Int)))) ” &&
  “ ((used + (Znth i groups_data (0 : Int))) <= capacity) ” &&
  “ (GreedyPrefixState ((@sublist Int) ((0 : Int)) ((i + 1)) (groups_data)) capacity buses (used + (Znth i groups_data (0 : Int)))) ”
  &&  (intArray.full groups n groups_data)
) ∨
(
forall (groups_data : (List Int)) (n : Int) (capacity : Int) (i : Int) (buses : Int) (used : Int) ,
forall (PreH1 : ((used + (Znth i groups_data (0 : Int))) <= capacity)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Int) (groups_data)))) (PreH4 : (((@Zlength Int) (groups_data)) <= 100)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (groups_data)))) -> ((1 <= (Znth k groups_data (0 : Int))) ∧ ((Znth k groups_data (0 : Int)) <= capacity)))) (PreH8 : (n = ((@Zlength Int) (groups_data)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= buses)) (PreH12 : (buses <= (i + 1))) (PreH13 : ((0 : Int) <= used)) (PreH14 : (used <= capacity)) (PreH15 : (GreedyPrefixState ((@sublist Int) ((0 : Int)) (i) (groups_data)) capacity buses used)) ,
  TT && emp 
|--
  “ (GreedyPrefixState ((@sublist Int) ((0 : Int)) ((i + 1)) (groups_data)) capacity buses (used + (Znth i groups_data (0 : Int)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_2_split_goal_1 : Prop :=
  forall (groups_data : (List Int)) (n : Int) (capacity : Int) (i : Int) (buses : Int) (used : Int) ,
forall (PreH1 : ((used + (Znth i groups_data (0 : Int))) <= capacity)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Int) (groups_data)))) (PreH4 : (((@Zlength Int) (groups_data)) <= 100)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (groups_data)))) -> ((1 <= (Znth k groups_data (0 : Int))) ∧ ((Znth k groups_data (0 : Int)) <= capacity)))) (PreH8 : (n = ((@Zlength Int) (groups_data)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= buses)) (PreH12 : (buses <= (i + 1))) (PreH13 : ((0 : Int) <= used)) (PreH14 : (used <= capacity)) (PreH15 : (GreedyPrefixState ((@sublist Int) ((0 : Int)) (i) (groups_data)) capacity buses used)) ,
  (GreedyPrefixState ((@sublist Int) ((0 : Int)) ((i + 1)) (groups_data)) capacity buses (used + (Znth i groups_data (0 : Int))))

noncomputable def solver_return_wit_1 : Prop :=
  (
forall (groups_data : (List Int)) (groups : Int) (n : Int) (capacity : Int) (i : Int) (buses : Int) (used : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= ((@Zlength Int) (groups_data)))) (PreH3 : (((@Zlength Int) (groups_data)) <= 100)) (PreH4 : (1 <= capacity)) (PreH5 : (capacity <= 100)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (groups_data)))) -> ((1 <= (Znth k groups_data (0 : Int))) ∧ ((Znth k groups_data (0 : Int)) <= capacity)))) (PreH7 : (n = ((@Zlength Int) (groups_data)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= buses)) (PreH11 : (buses <= (i + 1))) (PreH12 : ((0 : Int) <= used)) (PreH13 : (used <= capacity)) (PreH14 : (GreedyPrefixState ((@sublist Int) ((0 : Int)) (i) (groups_data)) capacity buses used)) ,
  (intArray.full groups n groups_data)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P015_435A_queue_on_bus_stop_lib.Spec  capacity groups_data buses) ”
  &&  (intArray.full groups n groups_data)
) ∨
(
forall (groups_data : (List Int)) (n : Int) (capacity : Int) (i : Int) (buses : Int) (used : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= ((@Zlength Int) (groups_data)))) (PreH3 : (((@Zlength Int) (groups_data)) <= 100)) (PreH4 : (1 <= capacity)) (PreH5 : (capacity <= 100)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (groups_data)))) -> ((1 <= (Znth k groups_data (0 : Int))) ∧ ((Znth k groups_data (0 : Int)) <= capacity)))) (PreH7 : (n = ((@Zlength Int) (groups_data)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= buses)) (PreH11 : (buses <= (i + 1))) (PreH12 : ((0 : Int) <= used)) (PreH13 : (used <= capacity)) (PreH14 : (GreedyPrefixState ((@sublist Int) ((0 : Int)) (i) (groups_data)) capacity buses used)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P015_435A_queue_on_bus_stop_lib.Spec  capacity groups_data buses) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 : Prop :=
  forall (groups_data : (List Int)) (n : Int) (capacity : Int) (i : Int) (buses : Int) (used : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= ((@Zlength Int) (groups_data)))) (PreH3 : (((@Zlength Int) (groups_data)) <= 100)) (PreH4 : (1 <= capacity)) (PreH5 : (capacity <= 100)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (groups_data)))) -> ((1 <= (Znth k groups_data (0 : Int))) ∧ ((Znth k groups_data (0 : Int)) <= capacity)))) (PreH7 : (n = ((@Zlength Int) (groups_data)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= buses)) (PreH11 : (buses <= (i + 1))) (PreH12 : ((0 : Int) <= used)) (PreH13 : (used <= capacity)) (PreH14 : (GreedyPrefixState ((@sublist Int) ((0 : Int)) (i) (groups_data)) capacity buses used)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P015_435A_queue_on_bus_stop_lib.Spec  capacity groups_data buses)

noncomputable def solver_partial_solve_wit_1 : Prop :=
  forall (groups_data : (List Int)) (groups : Int) (n : Int) (capacity : Int) (i : Int) (buses : Int) (used : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= ((@Zlength Int) (groups_data)))) (PreH3 : (((@Zlength Int) (groups_data)) <= 100)) (PreH4 : (1 <= capacity)) (PreH5 : (capacity <= 100)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (groups_data)))) -> ((1 <= (Znth k groups_data (0 : Int))) ∧ ((Znth k groups_data (0 : Int)) <= capacity)))) (PreH7 : (n = ((@Zlength Int) (groups_data)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= buses)) (PreH11 : (buses <= (i + 1))) (PreH12 : ((0 : Int) <= used)) (PreH13 : (used <= capacity)) (PreH14 : (GreedyPrefixState ((@sublist Int) ((0 : Int)) (i) (groups_data)) capacity buses used)) ,
  (intArray.full groups n groups_data)
|--
  “ (i < n) ” &&
  “ (1 <= ((@Zlength Int) (groups_data))) ” &&
  “ (((@Zlength Int) (groups_data)) <= 100) ” &&
  “ (1 <= capacity) ” &&
  “ (capacity <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (groups_data)))) -> ((1 <= (Znth k groups_data (0 : Int))) ∧ ((Znth k groups_data (0 : Int)) <= capacity))) ” &&
  “ (n = ((@Zlength Int) (groups_data))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= buses) ” &&
  “ (buses <= (i + 1)) ” &&
  “ ((0 : Int) <= used) ” &&
  “ (used <= capacity) ” &&
  “ (GreedyPrefixState ((@sublist Int) ((0 : Int)) (i) (groups_data)) capacity buses used) ”
  &&  (((groups + (i * sizeof(INT)))) # Int |-> ((Znth i groups_data (0 : Int))))
  ** (intArray.missing_i groups i (0 : Int) n groups_data)

noncomputable def solver_partial_solve_wit_2 : Prop :=
  forall (groups_data : (List Int)) (groups : Int) (n : Int) (capacity : Int) (i : Int) (buses : Int) (used : Int) ,
forall (PreH1 : ((used + (Znth i groups_data (0 : Int))) > capacity)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Int) (groups_data)))) (PreH4 : (((@Zlength Int) (groups_data)) <= 100)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (groups_data)))) -> ((1 <= (Znth k groups_data (0 : Int))) ∧ ((Znth k groups_data (0 : Int)) <= capacity)))) (PreH8 : (n = ((@Zlength Int) (groups_data)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= buses)) (PreH12 : (buses <= (i + 1))) (PreH13 : ((0 : Int) <= used)) (PreH14 : (used <= capacity)) (PreH15 : (GreedyPrefixState ((@sublist Int) ((0 : Int)) (i) (groups_data)) capacity buses used)) ,
  (intArray.full groups n groups_data)
|--
  “ ((used + (Znth i groups_data (0 : Int))) > capacity) ” &&
  “ (i < n) ” &&
  “ (1 <= ((@Zlength Int) (groups_data))) ” &&
  “ (((@Zlength Int) (groups_data)) <= 100) ” &&
  “ (1 <= capacity) ” &&
  “ (capacity <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (groups_data)))) -> ((1 <= (Znth k groups_data (0 : Int))) ∧ ((Znth k groups_data (0 : Int)) <= capacity))) ” &&
  “ (n = ((@Zlength Int) (groups_data))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= buses) ” &&
  “ (buses <= (i + 1)) ” &&
  “ ((0 : Int) <= used) ” &&
  “ (used <= capacity) ” &&
  “ (GreedyPrefixState ((@sublist Int) ((0 : Int)) (i) (groups_data)) capacity buses used) ”
  &&  (((groups + (i * sizeof(INT)))) # Int |-> ((Znth i groups_data (0 : Int))))
  ** (intArray.missing_i groups i (0 : Int) n groups_data)

noncomputable def solver_partial_solve_wit_3 : Prop :=
  forall (groups_data : (List Int)) (groups : Int) (n : Int) (capacity : Int) (i : Int) (buses : Int) (used : Int) ,
forall (PreH1 : ((used + (Znth i groups_data (0 : Int))) <= capacity)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Int) (groups_data)))) (PreH4 : (((@Zlength Int) (groups_data)) <= 100)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (groups_data)))) -> ((1 <= (Znth k groups_data (0 : Int))) ∧ ((Znth k groups_data (0 : Int)) <= capacity)))) (PreH8 : (n = ((@Zlength Int) (groups_data)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= buses)) (PreH12 : (buses <= (i + 1))) (PreH13 : ((0 : Int) <= used)) (PreH14 : (used <= capacity)) (PreH15 : (GreedyPrefixState ((@sublist Int) ((0 : Int)) (i) (groups_data)) capacity buses used)) ,
  (intArray.full groups n groups_data)
|--
  “ ((used + (Znth i groups_data (0 : Int))) <= capacity) ” &&
  “ (i < n) ” &&
  “ (1 <= ((@Zlength Int) (groups_data))) ” &&
  “ (((@Zlength Int) (groups_data)) <= 100) ” &&
  “ (1 <= capacity) ” &&
  “ (capacity <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (groups_data)))) -> ((1 <= (Znth k groups_data (0 : Int))) ∧ ((Znth k groups_data (0 : Int)) <= capacity))) ” &&
  “ (n = ((@Zlength Int) (groups_data))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= buses) ” &&
  “ (buses <= (i + 1)) ” &&
  “ ((0 : Int) <= used) ” &&
  “ (used <= capacity) ” &&
  “ (GreedyPrefixState ((@sublist Int) ((0 : Int)) (i) (groups_data)) capacity buses used) ”
  &&  (((groups + (i * sizeof(INT)))) # Int |-> ((Znth i groups_data (0 : Int))))
  ** (intArray.missing_i groups i (0 : Int) n groups_data)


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
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3
  proof_of_solver_entail_wit_1 : solver_entail_wit_1
  proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1
  proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2
  proof_of_solver_return_wit_1 : solver_return_wit_1

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P015_435A_queue_on_bus_stop_goal
