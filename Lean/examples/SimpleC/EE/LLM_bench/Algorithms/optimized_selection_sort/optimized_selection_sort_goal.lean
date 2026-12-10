import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Algorithms.optimized_selection_sort.optimized_selection_sort_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.optimized_selection_sort.optimized_selection_sort_goal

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

noncomputable def optimized_selection_sort_safety_wit_1 : Prop :=
  forall (input : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (((@Zlength Int) (input)) = n)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a n input)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def optimized_selection_sort_safety_wit_2 : Prop :=
  forall (input : (List Int)) (a : Int) (n : Int) (cur : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (((@Zlength Int) (input)) = n)) (PreH4 : (((@Zlength Int) (cur)) = n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (i < INT_MAX)) (PreH8 : (Permutation input cur)) (PreH9 : (increasing ((@sublist Int) ((0 : Int)) (i) (cur)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur) ((0 : Int))) <= ((@Znth Int) (q) (cur) ((0 : Int)))))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a n cur)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def optimized_selection_sort_safety_wit_3 : Prop :=
  forall (input : (List Int)) (a : Int) (n : Int) (cur : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (((@Zlength Int) (input)) = n)) (PreH4 : (((@Zlength Int) (cur)) = n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (i < INT_MAX)) (PreH8 : (Permutation input cur)) (PreH9 : (increasing ((@sublist Int) ((0 : Int)) (i) (cur)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur) ((0 : Int))) <= ((@Znth Int) (q) (cur) ((0 : Int)))))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a n cur)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def optimized_selection_sort_safety_wit_4 : Prop :=
  forall (input : (List Int)) (a : Int) (n : Int) (cur : (List Int)) (i : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength Int) (cur)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (i < INT_MAX)) (PreH9 : (Permutation input cur)) (PreH10 : (increasing ((@sublist Int) ((0 : Int)) (i) (cur)))) (PreH11 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur) ((0 : Int))) <= ((@Znth Int) (q) (cur) ((0 : Int)))))) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "min_index" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a n cur)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def optimized_selection_sort_safety_wit_5 : Prop :=
  forall (input : (List Int)) (a : Int) (n : Int) (cur : (List Int)) (i : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength Int) (cur)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (i < INT_MAX)) (PreH9 : (Permutation input cur)) (PreH10 : (increasing ((@sublist Int) ((0 : Int)) (i) (cur)))) (PreH11 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur) ((0 : Int))) <= ((@Znth Int) (q) (cur) ((0 : Int)))))) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "min_index" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a n cur)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def optimized_selection_sort_safety_wit_6 : Prop :=
  forall (input : (List Int)) (a : Int) (n : Int) (cur : (List Int)) (i : Int) (min_index : Int) (j : Int) ,
forall (PreH1 : ((Znth j cur (0 : Int)) < (Znth min_index cur (0 : Int)))) (PreH2 : (j < n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((@Zlength Int) (input)) = n)) (PreH6 : (((@Zlength Int) (cur)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (i <= min_index)) (PreH10 : (min_index < j)) (PreH11 : ((i + 1) <= j)) (PreH12 : (j <= n)) (PreH13 : (Permutation input cur)) (PreH14 : (increasing ((@sublist Int) ((0 : Int)) (i) (cur)))) (PreH15 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur) ((0 : Int))) <= ((@Znth Int) (q) (cur) ((0 : Int)))))) (PreH16 : (selection_minimum ((@sublist Int) (i) (j) (cur)) ((@Znth Int) (min_index) (cur) ((0 : Int))))) ,
  (intArray.full a n cur)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "min_index" ) )) # Int |-> (j))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def optimized_selection_sort_safety_wit_7 : Prop :=
  forall (input : (List Int)) (a : Int) (n : Int) (cur : (List Int)) (i : Int) (min_index : Int) (j : Int) ,
forall (PreH1 : ((Znth j cur (0 : Int)) < (Znth min_index cur (0 : Int)))) (PreH2 : (j < n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((@Zlength Int) (input)) = n)) (PreH6 : (((@Zlength Int) (cur)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (i <= min_index)) (PreH10 : (min_index < j)) (PreH11 : ((i + 1) <= j)) (PreH12 : (j <= n)) (PreH13 : (Permutation input cur)) (PreH14 : (increasing ((@sublist Int) ((0 : Int)) (i) (cur)))) (PreH15 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur) ((0 : Int))) <= ((@Znth Int) (q) (cur) ((0 : Int)))))) (PreH16 : (selection_minimum ((@sublist Int) (i) (j) (cur)) ((@Znth Int) (min_index) (cur) ((0 : Int))))) ,
  (intArray.full a n cur)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "min_index" ) )) # Int |-> (j))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def optimized_selection_sort_safety_wit_8 : Prop :=
  forall (input : (List Int)) (a : Int) (n : Int) (cur : (List Int)) (i : Int) (min_index : Int) (j : Int) ,
forall (PreH1 : ((Znth j cur (0 : Int)) >= (Znth min_index cur (0 : Int)))) (PreH2 : (j < n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((@Zlength Int) (input)) = n)) (PreH6 : (((@Zlength Int) (cur)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (i <= min_index)) (PreH10 : (min_index < j)) (PreH11 : ((i + 1) <= j)) (PreH12 : (j <= n)) (PreH13 : (Permutation input cur)) (PreH14 : (increasing ((@sublist Int) ((0 : Int)) (i) (cur)))) (PreH15 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur) ((0 : Int))) <= ((@Znth Int) (q) (cur) ((0 : Int)))))) (PreH16 : (selection_minimum ((@sublist Int) (i) (j) (cur)) ((@Znth Int) (min_index) (cur) ((0 : Int))))) ,
  (intArray.full a n cur)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "min_index" ) )) # Int |-> (min_index))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def optimized_selection_sort_safety_wit_9 : Prop :=
  forall (input : (List Int)) (a : Int) (n : Int) (cur : (List Int)) (i : Int) (min_index : Int) (j : Int) ,
forall (PreH1 : ((Znth j cur (0 : Int)) >= (Znth min_index cur (0 : Int)))) (PreH2 : (j < n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((@Zlength Int) (input)) = n)) (PreH6 : (((@Zlength Int) (cur)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (i <= min_index)) (PreH10 : (min_index < j)) (PreH11 : ((i + 1) <= j)) (PreH12 : (j <= n)) (PreH13 : (Permutation input cur)) (PreH14 : (increasing ((@sublist Int) ((0 : Int)) (i) (cur)))) (PreH15 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur) ((0 : Int))) <= ((@Znth Int) (q) (cur) ((0 : Int)))))) (PreH16 : (selection_minimum ((@sublist Int) (i) (j) (cur)) ((@Znth Int) (min_index) (cur) ((0 : Int))))) ,
  (intArray.full a n cur)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "min_index" ) )) # Int |-> (min_index))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def optimized_selection_sort_safety_wit_10 : Prop :=
  forall (input : (List Int)) (a : Int) (n : Int) (cur : (List Int)) (i : Int) (min_index : Int) (j : Int) ,
forall (PreH1 : (min_index ≠ i)) (PreH2 : (j >= n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((@Zlength Int) (input)) = n)) (PreH6 : (((@Zlength Int) (cur)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (i <= min_index)) (PreH10 : (min_index < j)) (PreH11 : ((i + 1) <= j)) (PreH12 : (j <= n)) (PreH13 : (Permutation input cur)) (PreH14 : (increasing ((@sublist Int) ((0 : Int)) (i) (cur)))) (PreH15 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur) ((0 : Int))) <= ((@Znth Int) (q) (cur) ((0 : Int)))))) (PreH16 : (selection_minimum ((@sublist Int) (i) (j) (cur)) ((@Znth Int) (min_index) (cur) ((0 : Int))))) ,
  (intArray.full a n ((@replace_Znth Int) (min_index) ((Znth i cur (0 : Int))) (((@replace_Znth Int) (i) ((Znth min_index cur (0 : Int))) (cur)))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def optimized_selection_sort_safety_wit_11 : Prop :=
  forall (input : (List Int)) (a : Int) (n : Int) (cur : (List Int)) (i : Int) (min_index : Int) (j : Int) ,
forall (PreH1 : (min_index ≠ i)) (PreH2 : (j >= n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((@Zlength Int) (input)) = n)) (PreH6 : (((@Zlength Int) (cur)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (i <= min_index)) (PreH10 : (min_index < j)) (PreH11 : ((i + 1) <= j)) (PreH12 : (j <= n)) (PreH13 : (Permutation input cur)) (PreH14 : (increasing ((@sublist Int) ((0 : Int)) (i) (cur)))) (PreH15 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur) ((0 : Int))) <= ((@Znth Int) (q) (cur) ((0 : Int)))))) (PreH16 : (selection_minimum ((@sublist Int) (i) (j) (cur)) ((@Znth Int) (min_index) (cur) ((0 : Int))))) ,
  (intArray.full a n ((@replace_Znth Int) (min_index) ((Znth i cur (0 : Int))) (((@replace_Znth Int) (i) ((Znth min_index cur (0 : Int))) (cur)))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def optimized_selection_sort_safety_wit_12 : Prop :=
  forall (input : (List Int)) (a : Int) (n : Int) (cur : (List Int)) (i : Int) (min_index : Int) (j : Int) ,
forall (PreH1 : (min_index = i)) (PreH2 : (j >= n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((@Zlength Int) (input)) = n)) (PreH6 : (((@Zlength Int) (cur)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (i <= min_index)) (PreH10 : (min_index < j)) (PreH11 : ((i + 1) <= j)) (PreH12 : (j <= n)) (PreH13 : (Permutation input cur)) (PreH14 : (increasing ((@sublist Int) ((0 : Int)) (i) (cur)))) (PreH15 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur) ((0 : Int))) <= ((@Znth Int) (q) (cur) ((0 : Int)))))) (PreH16 : (selection_minimum ((@sublist Int) (i) (j) (cur)) ((@Znth Int) (min_index) (cur) ((0 : Int))))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a n cur)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def optimized_selection_sort_safety_wit_13 : Prop :=
  forall (input : (List Int)) (a : Int) (n : Int) (cur : (List Int)) (i : Int) (min_index : Int) (j : Int) ,
forall (PreH1 : (min_index = i)) (PreH2 : (j >= n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((@Zlength Int) (input)) = n)) (PreH6 : (((@Zlength Int) (cur)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (i <= min_index)) (PreH10 : (min_index < j)) (PreH11 : ((i + 1) <= j)) (PreH12 : (j <= n)) (PreH13 : (Permutation input cur)) (PreH14 : (increasing ((@sublist Int) ((0 : Int)) (i) (cur)))) (PreH15 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur) ((0 : Int))) <= ((@Znth Int) (q) (cur) ((0 : Int)))))) (PreH16 : (selection_minimum ((@sublist Int) (i) (j) (cur)) ((@Znth Int) (min_index) (cur) ((0 : Int))))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a n cur)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def optimized_selection_sort_entail_wit_1 : Prop :=
  (
forall (input : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (((@Zlength Int) (input)) = n)) ,
  ((( &( "i" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a n input)
|--
  EX cur : (List Int), EX i : Int,
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (((@Zlength Int) (cur)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (i < INT_MAX) ” &&
  “ (Permutation input cur) ” &&
  “ (increasing ((@sublist Int) ((0 : Int)) (i) (cur))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur) ((0 : Int))) <= ((@Znth Int) (q) (cur) ((0 : Int))))) ”
  &&  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a n cur)
) ∨
(
forall (input : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (((@Zlength Int) (input)) = n)) ,
  TT && emp 
|--
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (0 : Int))) ∧ ((0 : Int) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (input) ((0 : Int))) <= ((@Znth Int) (q) (input) ((0 : Int))))) ” &&
  “ (increasing ((@sublist Int) ((0 : Int)) ((0 : Int)) (input))) ” &&
  “ (Permutation input input) ”
  &&  emp
)

noncomputable def optimized_selection_sort_entail_wit_1_split_goal_1 : Prop :=
  forall (input : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (((@Zlength Int) (input)) = n)) ,
  forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (0 : Int))) ∧ ((0 : Int) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (input) ((0 : Int))) <= ((@Znth Int) (q) (input) ((0 : Int)))))

noncomputable def optimized_selection_sort_entail_wit_1_split_goal_2 : Prop :=
  forall (input : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (((@Zlength Int) (input)) = n)) ,
  (increasing ((@sublist Int) ((0 : Int)) ((0 : Int)) (input)))

noncomputable def optimized_selection_sort_entail_wit_1_split_goal_3 : Prop :=
  forall (input : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (((@Zlength Int) (input)) = n)) ,
  (Permutation input input)

noncomputable def optimized_selection_sort_entail_wit_2 : Prop :=
  (
forall (input : (List Int)) (a : Int) (n : Int) (cur : (List Int)) (i : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength Int) (cur)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (i < INT_MAX)) (PreH9 : (Permutation input cur)) (PreH10 : (increasing ((@sublist Int) ((0 : Int)) (i) (cur)))) (PreH11 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur) ((0 : Int))) <= ((@Znth Int) (q) (cur) ((0 : Int)))))) ,
  ((( &( "j" ) )) # Int |-> ((i + 1)))
  ** ((( &( "min_index" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a n cur)
|--
  EX cur_2 : (List Int), EX i_2 : Int, EX min_index : Int, EX j : Int,
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (((@Zlength Int) (cur_2)) = n) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ ((i_2 + 1) < n) ” &&
  “ (i_2 <= min_index) ” &&
  “ (min_index < j) ” &&
  “ ((i_2 + 1) <= j) ” &&
  “ (j <= n) ” &&
  “ (Permutation input cur_2) ” &&
  “ (increasing ((@sublist Int) ((0 : Int)) (i_2) (cur_2))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i_2)) ∧ (i_2 <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur_2) ((0 : Int))) <= ((@Znth Int) (q) (cur_2) ((0 : Int))))) ” &&
  “ (selection_minimum ((@sublist Int) (i_2) (j) (cur_2)) ((@Znth Int) (min_index) (cur_2) ((0 : Int)))) ”
  &&  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "min_index" ) )) # Int |-> (min_index))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full a n cur_2)
) ∨
(
forall (input : (List Int)) (n : Int) (cur : (List Int)) (i : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength Int) (cur)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (i < INT_MAX)) (PreH9 : (Permutation input cur)) (PreH10 : (increasing ((@sublist Int) ((0 : Int)) (i) (cur)))) (PreH11 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur) ((0 : Int))) <= ((@Znth Int) (q) (cur) ((0 : Int)))))) ,
  TT && emp 
|--
  “ (selection_minimum ((@sublist Int) (i) ((i + 1)) (cur)) ((@Znth Int) (i) (cur) ((0 : Int)))) ”
  &&  emp
)

noncomputable def optimized_selection_sort_entail_wit_2_split_goal_1 : Prop :=
  forall (input : (List Int)) (n : Int) (cur : (List Int)) (i : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength Int) (cur)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (i < INT_MAX)) (PreH9 : (Permutation input cur)) (PreH10 : (increasing ((@sublist Int) ((0 : Int)) (i) (cur)))) (PreH11 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur) ((0 : Int))) <= ((@Znth Int) (q) (cur) ((0 : Int)))))) ,
  (selection_minimum ((@sublist Int) (i) ((i + 1)) (cur)) ((@Znth Int) (i) (cur) ((0 : Int))))

noncomputable def optimized_selection_sort_entail_wit_3_1 : Prop :=
  (
forall (input : (List Int)) (a : Int) (n : Int) (cur : (List Int)) (i : Int) (min_index : Int) (j : Int) ,
forall (PreH1 : ((Znth j cur (0 : Int)) < (Znth min_index cur (0 : Int)))) (PreH2 : (j < n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((@Zlength Int) (input)) = n)) (PreH6 : (((@Zlength Int) (cur)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (i <= min_index)) (PreH10 : (min_index < j)) (PreH11 : ((i + 1) <= j)) (PreH12 : (j <= n)) (PreH13 : (Permutation input cur)) (PreH14 : (increasing ((@sublist Int) ((0 : Int)) (i) (cur)))) (PreH15 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur) ((0 : Int))) <= ((@Znth Int) (q) (cur) ((0 : Int)))))) (PreH16 : (selection_minimum ((@sublist Int) (i) (j) (cur)) ((@Znth Int) (min_index) (cur) ((0 : Int))))) ,
  (intArray.full a n cur)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "min_index" ) )) # Int |-> (j))
  ** ((( &( "j" ) )) # Int |-> ((j + 1)))
|--
  EX cur_2 : (List Int), EX i_2 : Int, EX min_index_2 : Int, EX j_2 : Int,
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (((@Zlength Int) (cur_2)) = n) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ ((i_2 + 1) < n) ” &&
  “ (i_2 <= min_index_2) ” &&
  “ (min_index_2 < j_2) ” &&
  “ ((i_2 + 1) <= j_2) ” &&
  “ (j_2 <= n) ” &&
  “ (Permutation input cur_2) ” &&
  “ (increasing ((@sublist Int) ((0 : Int)) (i_2) (cur_2))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i_2)) ∧ (i_2 <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur_2) ((0 : Int))) <= ((@Znth Int) (q) (cur_2) ((0 : Int))))) ” &&
  “ (selection_minimum ((@sublist Int) (i_2) (j_2) (cur_2)) ((@Znth Int) (min_index_2) (cur_2) ((0 : Int)))) ”
  &&  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "min_index" ) )) # Int |-> (min_index_2))
  ** ((( &( "j" ) )) # Int |-> (j_2))
  ** (intArray.full a n cur_2)
) ∨
(
forall (input : (List Int)) (n : Int) (cur : (List Int)) (i : Int) (min_index : Int) (j : Int) ,
forall (PreH1 : ((Znth j cur (0 : Int)) < (Znth min_index cur (0 : Int)))) (PreH2 : (j < n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((@Zlength Int) (input)) = n)) (PreH6 : (((@Zlength Int) (cur)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (i <= min_index)) (PreH10 : (min_index < j)) (PreH11 : ((i + 1) <= j)) (PreH12 : (j <= n)) (PreH13 : (Permutation input cur)) (PreH14 : (increasing ((@sublist Int) ((0 : Int)) (i) (cur)))) (PreH15 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur) ((0 : Int))) <= ((@Znth Int) (q) (cur) ((0 : Int)))))) (PreH16 : (selection_minimum ((@sublist Int) (i) (j) (cur)) ((@Znth Int) (min_index) (cur) ((0 : Int))))) ,
  TT && emp 
|--
  “ (selection_minimum ((@sublist Int) (i) ((j + 1)) (cur)) ((@Znth Int) (j) (cur) ((0 : Int)))) ”
  &&  emp
)

noncomputable def optimized_selection_sort_entail_wit_3_1_split_goal_1 : Prop :=
  forall (input : (List Int)) (n : Int) (cur : (List Int)) (i : Int) (min_index : Int) (j : Int) ,
forall (PreH1 : ((Znth j cur (0 : Int)) < (Znth min_index cur (0 : Int)))) (PreH2 : (j < n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((@Zlength Int) (input)) = n)) (PreH6 : (((@Zlength Int) (cur)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (i <= min_index)) (PreH10 : (min_index < j)) (PreH11 : ((i + 1) <= j)) (PreH12 : (j <= n)) (PreH13 : (Permutation input cur)) (PreH14 : (increasing ((@sublist Int) ((0 : Int)) (i) (cur)))) (PreH15 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur) ((0 : Int))) <= ((@Znth Int) (q) (cur) ((0 : Int)))))) (PreH16 : (selection_minimum ((@sublist Int) (i) (j) (cur)) ((@Znth Int) (min_index) (cur) ((0 : Int))))) ,
  (selection_minimum ((@sublist Int) (i) ((j + 1)) (cur)) ((@Znth Int) (j) (cur) ((0 : Int))))

noncomputable def optimized_selection_sort_entail_wit_3_2 : Prop :=
  (
forall (input : (List Int)) (a : Int) (n : Int) (cur : (List Int)) (i : Int) (min_index : Int) (j : Int) ,
forall (PreH1 : ((Znth j cur (0 : Int)) >= (Znth min_index cur (0 : Int)))) (PreH2 : (j < n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((@Zlength Int) (input)) = n)) (PreH6 : (((@Zlength Int) (cur)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (i <= min_index)) (PreH10 : (min_index < j)) (PreH11 : ((i + 1) <= j)) (PreH12 : (j <= n)) (PreH13 : (Permutation input cur)) (PreH14 : (increasing ((@sublist Int) ((0 : Int)) (i) (cur)))) (PreH15 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur) ((0 : Int))) <= ((@Znth Int) (q) (cur) ((0 : Int)))))) (PreH16 : (selection_minimum ((@sublist Int) (i) (j) (cur)) ((@Znth Int) (min_index) (cur) ((0 : Int))))) ,
  (intArray.full a n cur)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "min_index" ) )) # Int |-> (min_index))
  ** ((( &( "j" ) )) # Int |-> ((j + 1)))
|--
  EX cur_2 : (List Int), EX i_2 : Int, EX min_index_2 : Int, EX j_2 : Int,
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (((@Zlength Int) (cur_2)) = n) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ ((i_2 + 1) < n) ” &&
  “ (i_2 <= min_index_2) ” &&
  “ (min_index_2 < j_2) ” &&
  “ ((i_2 + 1) <= j_2) ” &&
  “ (j_2 <= n) ” &&
  “ (Permutation input cur_2) ” &&
  “ (increasing ((@sublist Int) ((0 : Int)) (i_2) (cur_2))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i_2)) ∧ (i_2 <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur_2) ((0 : Int))) <= ((@Znth Int) (q) (cur_2) ((0 : Int))))) ” &&
  “ (selection_minimum ((@sublist Int) (i_2) (j_2) (cur_2)) ((@Znth Int) (min_index_2) (cur_2) ((0 : Int)))) ”
  &&  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "min_index" ) )) # Int |-> (min_index_2))
  ** ((( &( "j" ) )) # Int |-> (j_2))
  ** (intArray.full a n cur_2)
) ∨
(
forall (input : (List Int)) (n : Int) (cur : (List Int)) (i : Int) (min_index : Int) (j : Int) ,
forall (PreH1 : ((Znth j cur (0 : Int)) >= (Znth min_index cur (0 : Int)))) (PreH2 : (j < n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((@Zlength Int) (input)) = n)) (PreH6 : (((@Zlength Int) (cur)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (i <= min_index)) (PreH10 : (min_index < j)) (PreH11 : ((i + 1) <= j)) (PreH12 : (j <= n)) (PreH13 : (Permutation input cur)) (PreH14 : (increasing ((@sublist Int) ((0 : Int)) (i) (cur)))) (PreH15 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur) ((0 : Int))) <= ((@Znth Int) (q) (cur) ((0 : Int)))))) (PreH16 : (selection_minimum ((@sublist Int) (i) (j) (cur)) ((@Znth Int) (min_index) (cur) ((0 : Int))))) ,
  TT && emp 
|--
  “ (selection_minimum ((@sublist Int) (i) ((j + 1)) (cur)) ((@Znth Int) (min_index) (cur) ((0 : Int)))) ”
  &&  emp
)

noncomputable def optimized_selection_sort_entail_wit_3_2_split_goal_1 : Prop :=
  forall (input : (List Int)) (n : Int) (cur : (List Int)) (i : Int) (min_index : Int) (j : Int) ,
forall (PreH1 : ((Znth j cur (0 : Int)) >= (Znth min_index cur (0 : Int)))) (PreH2 : (j < n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((@Zlength Int) (input)) = n)) (PreH6 : (((@Zlength Int) (cur)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (i <= min_index)) (PreH10 : (min_index < j)) (PreH11 : ((i + 1) <= j)) (PreH12 : (j <= n)) (PreH13 : (Permutation input cur)) (PreH14 : (increasing ((@sublist Int) ((0 : Int)) (i) (cur)))) (PreH15 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur) ((0 : Int))) <= ((@Znth Int) (q) (cur) ((0 : Int)))))) (PreH16 : (selection_minimum ((@sublist Int) (i) (j) (cur)) ((@Znth Int) (min_index) (cur) ((0 : Int))))) ,
  (selection_minimum ((@sublist Int) (i) ((j + 1)) (cur)) ((@Znth Int) (min_index) (cur) ((0 : Int))))

noncomputable def optimized_selection_sort_entail_wit_4_1 : Prop :=
  (
forall (input : (List Int)) (a : Int) (n : Int) (cur : (List Int)) (i : Int) (min_index : Int) (j : Int) ,
forall (PreH1 : (min_index ≠ i)) (PreH2 : (j >= n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((@Zlength Int) (input)) = n)) (PreH6 : (((@Zlength Int) (cur)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (i <= min_index)) (PreH10 : (min_index < j)) (PreH11 : ((i + 1) <= j)) (PreH12 : (j <= n)) (PreH13 : (Permutation input cur)) (PreH14 : (increasing ((@sublist Int) ((0 : Int)) (i) (cur)))) (PreH15 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur) ((0 : Int))) <= ((@Znth Int) (q) (cur) ((0 : Int)))))) (PreH16 : (selection_minimum ((@sublist Int) (i) (j) (cur)) ((@Znth Int) (min_index) (cur) ((0 : Int))))) ,
  (intArray.full a n ((@replace_Znth Int) (min_index) ((Znth i cur (0 : Int))) (((@replace_Znth Int) (i) ((Znth min_index cur (0 : Int))) (cur)))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> ((i + 1)))
|--
  EX cur_2 : (List Int), EX i_2 : Int,
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (((@Zlength Int) (cur_2)) = n) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 <= n) ” &&
  “ (i_2 < INT_MAX) ” &&
  “ (Permutation input cur_2) ” &&
  “ (increasing ((@sublist Int) ((0 : Int)) (i_2) (cur_2))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i_2)) ∧ (i_2 <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur_2) ((0 : Int))) <= ((@Znth Int) (q) (cur_2) ((0 : Int))))) ”
  &&  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** (intArray.full a n cur_2)
) ∨
(
forall (input : (List Int)) (n : Int) (cur : (List Int)) (i : Int) (min_index : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (((@replace_Znth Int) (min_index) ((Znth i cur (0 : Int))) (((@replace_Znth Int) (i) ((Znth min_index cur (0 : Int))) (cur)))))) = n)) (PreH2 : (min_index ≠ i)) (PreH3 : (j >= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= INT_MAX)) (PreH6 : (((@Zlength Int) (input)) = n)) (PreH7 : (((@Zlength Int) (cur)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : ((i + 1) < n)) (PreH10 : (i <= min_index)) (PreH11 : (min_index < j)) (PreH12 : ((i + 1) <= j)) (PreH13 : (j <= n)) (PreH14 : (Permutation input cur)) (PreH15 : (increasing ((@sublist Int) ((0 : Int)) (i) (cur)))) (PreH16 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur) ((0 : Int))) <= ((@Znth Int) (q) (cur) ((0 : Int)))))) (PreH17 : (selection_minimum ((@sublist Int) (i) (j) (cur)) ((@Znth Int) (min_index) (cur) ((0 : Int))))) ,
  TT && emp 
|--
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (i + 1))) ∧ ((i + 1) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (((@replace_Znth Int) (min_index) ((Znth i cur (0 : Int))) (((@replace_Znth Int) (i) ((Znth min_index cur (0 : Int))) (cur))))) ((0 : Int))) <= ((@Znth Int) (q) (((@replace_Znth Int) (min_index) ((Znth i cur (0 : Int))) (((@replace_Znth Int) (i) ((Znth min_index cur (0 : Int))) (cur))))) ((0 : Int))))) ” &&
  “ (increasing ((@sublist Int) ((0 : Int)) ((i + 1)) (((@replace_Znth Int) (min_index) ((Znth i cur (0 : Int))) (((@replace_Znth Int) (i) ((Znth min_index cur (0 : Int))) (cur))))))) ” &&
  “ (Permutation input ((@replace_Znth Int) (min_index) ((Znth i cur (0 : Int))) (((@replace_Znth Int) (i) ((Znth min_index cur (0 : Int))) (cur))))) ”
  &&  emp
)

noncomputable def optimized_selection_sort_entail_wit_4_1_split_goal_1 : Prop :=
  forall (input : (List Int)) (n : Int) (cur : (List Int)) (i : Int) (min_index : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (((@replace_Znth Int) (min_index) ((Znth i cur (0 : Int))) (((@replace_Znth Int) (i) ((Znth min_index cur (0 : Int))) (cur)))))) = n)) (PreH2 : (min_index ≠ i)) (PreH3 : (j >= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= INT_MAX)) (PreH6 : (((@Zlength Int) (input)) = n)) (PreH7 : (((@Zlength Int) (cur)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : ((i + 1) < n)) (PreH10 : (i <= min_index)) (PreH11 : (min_index < j)) (PreH12 : ((i + 1) <= j)) (PreH13 : (j <= n)) (PreH14 : (Permutation input cur)) (PreH15 : (increasing ((@sublist Int) ((0 : Int)) (i) (cur)))) (PreH16 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur) ((0 : Int))) <= ((@Znth Int) (q) (cur) ((0 : Int)))))) (PreH17 : (selection_minimum ((@sublist Int) (i) (j) (cur)) ((@Znth Int) (min_index) (cur) ((0 : Int))))) ,
  forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (i + 1))) ∧ ((i + 1) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (((@replace_Znth Int) (min_index) ((Znth i cur (0 : Int))) (((@replace_Znth Int) (i) ((Znth min_index cur (0 : Int))) (cur))))) ((0 : Int))) <= ((@Znth Int) (q) (((@replace_Znth Int) (min_index) ((Znth i cur (0 : Int))) (((@replace_Znth Int) (i) ((Znth min_index cur (0 : Int))) (cur))))) ((0 : Int)))))

noncomputable def optimized_selection_sort_entail_wit_4_1_split_goal_2 : Prop :=
  forall (input : (List Int)) (n : Int) (cur : (List Int)) (i : Int) (min_index : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (((@replace_Znth Int) (min_index) ((Znth i cur (0 : Int))) (((@replace_Znth Int) (i) ((Znth min_index cur (0 : Int))) (cur)))))) = n)) (PreH2 : (min_index ≠ i)) (PreH3 : (j >= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= INT_MAX)) (PreH6 : (((@Zlength Int) (input)) = n)) (PreH7 : (((@Zlength Int) (cur)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : ((i + 1) < n)) (PreH10 : (i <= min_index)) (PreH11 : (min_index < j)) (PreH12 : ((i + 1) <= j)) (PreH13 : (j <= n)) (PreH14 : (Permutation input cur)) (PreH15 : (increasing ((@sublist Int) ((0 : Int)) (i) (cur)))) (PreH16 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur) ((0 : Int))) <= ((@Znth Int) (q) (cur) ((0 : Int)))))) (PreH17 : (selection_minimum ((@sublist Int) (i) (j) (cur)) ((@Znth Int) (min_index) (cur) ((0 : Int))))) ,
  (increasing ((@sublist Int) ((0 : Int)) ((i + 1)) (((@replace_Znth Int) (min_index) ((Znth i cur (0 : Int))) (((@replace_Znth Int) (i) ((Znth min_index cur (0 : Int))) (cur)))))))

noncomputable def optimized_selection_sort_entail_wit_4_1_split_goal_3 : Prop :=
  forall (input : (List Int)) (n : Int) (cur : (List Int)) (i : Int) (min_index : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (((@replace_Znth Int) (min_index) ((Znth i cur (0 : Int))) (((@replace_Znth Int) (i) ((Znth min_index cur (0 : Int))) (cur)))))) = n)) (PreH2 : (min_index ≠ i)) (PreH3 : (j >= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= INT_MAX)) (PreH6 : (((@Zlength Int) (input)) = n)) (PreH7 : (((@Zlength Int) (cur)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : ((i + 1) < n)) (PreH10 : (i <= min_index)) (PreH11 : (min_index < j)) (PreH12 : ((i + 1) <= j)) (PreH13 : (j <= n)) (PreH14 : (Permutation input cur)) (PreH15 : (increasing ((@sublist Int) ((0 : Int)) (i) (cur)))) (PreH16 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur) ((0 : Int))) <= ((@Znth Int) (q) (cur) ((0 : Int)))))) (PreH17 : (selection_minimum ((@sublist Int) (i) (j) (cur)) ((@Znth Int) (min_index) (cur) ((0 : Int))))) ,
  (Permutation input ((@replace_Znth Int) (min_index) ((Znth i cur (0 : Int))) (((@replace_Znth Int) (i) ((Znth min_index cur (0 : Int))) (cur)))))

noncomputable def optimized_selection_sort_entail_wit_4_2 : Prop :=
  (
forall (input : (List Int)) (a : Int) (n : Int) (cur : (List Int)) (i : Int) (min_index : Int) (j : Int) ,
forall (PreH1 : (min_index = i)) (PreH2 : (j >= n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((@Zlength Int) (input)) = n)) (PreH6 : (((@Zlength Int) (cur)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (i <= min_index)) (PreH10 : (min_index < j)) (PreH11 : ((i + 1) <= j)) (PreH12 : (j <= n)) (PreH13 : (Permutation input cur)) (PreH14 : (increasing ((@sublist Int) ((0 : Int)) (i) (cur)))) (PreH15 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur) ((0 : Int))) <= ((@Znth Int) (q) (cur) ((0 : Int)))))) (PreH16 : (selection_minimum ((@sublist Int) (i) (j) (cur)) ((@Znth Int) (min_index) (cur) ((0 : Int))))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> ((i + 1)))
  ** (intArray.full a n cur)
|--
  EX cur_2 : (List Int), EX i_2 : Int,
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (((@Zlength Int) (cur_2)) = n) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 <= n) ” &&
  “ (i_2 < INT_MAX) ” &&
  “ (Permutation input cur_2) ” &&
  “ (increasing ((@sublist Int) ((0 : Int)) (i_2) (cur_2))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i_2)) ∧ (i_2 <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur_2) ((0 : Int))) <= ((@Znth Int) (q) (cur_2) ((0 : Int))))) ”
  &&  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** (intArray.full a n cur_2)
) ∨
(
forall (input : (List Int)) (n : Int) (cur : (List Int)) (i : Int) (min_index : Int) (j : Int) ,
forall (PreH1 : (min_index = i)) (PreH2 : (j >= n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((@Zlength Int) (input)) = n)) (PreH6 : (((@Zlength Int) (cur)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (i <= min_index)) (PreH10 : (min_index < j)) (PreH11 : ((i + 1) <= j)) (PreH12 : (j <= n)) (PreH13 : (Permutation input cur)) (PreH14 : (increasing ((@sublist Int) ((0 : Int)) (i) (cur)))) (PreH15 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur) ((0 : Int))) <= ((@Znth Int) (q) (cur) ((0 : Int)))))) (PreH16 : (selection_minimum ((@sublist Int) (i) (j) (cur)) ((@Znth Int) (min_index) (cur) ((0 : Int))))) ,
  TT && emp 
|--
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (i + 1))) ∧ ((i + 1) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur) ((0 : Int))) <= ((@Znth Int) (q) (cur) ((0 : Int))))) ” &&
  “ (increasing ((@sublist Int) ((0 : Int)) ((i + 1)) (cur))) ”
  &&  emp
)

noncomputable def optimized_selection_sort_entail_wit_4_2_split_goal_1 : Prop :=
  forall (input : (List Int)) (n : Int) (cur : (List Int)) (i : Int) (min_index : Int) (j : Int) ,
forall (PreH1 : (min_index = i)) (PreH2 : (j >= n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((@Zlength Int) (input)) = n)) (PreH6 : (((@Zlength Int) (cur)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (i <= min_index)) (PreH10 : (min_index < j)) (PreH11 : ((i + 1) <= j)) (PreH12 : (j <= n)) (PreH13 : (Permutation input cur)) (PreH14 : (increasing ((@sublist Int) ((0 : Int)) (i) (cur)))) (PreH15 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur) ((0 : Int))) <= ((@Znth Int) (q) (cur) ((0 : Int)))))) (PreH16 : (selection_minimum ((@sublist Int) (i) (j) (cur)) ((@Znth Int) (min_index) (cur) ((0 : Int))))) ,
  forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (i + 1))) ∧ ((i + 1) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur) ((0 : Int))) <= ((@Znth Int) (q) (cur) ((0 : Int)))))

noncomputable def optimized_selection_sort_entail_wit_4_2_split_goal_2 : Prop :=
  forall (input : (List Int)) (n : Int) (cur : (List Int)) (i : Int) (min_index : Int) (j : Int) ,
forall (PreH1 : (min_index = i)) (PreH2 : (j >= n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((@Zlength Int) (input)) = n)) (PreH6 : (((@Zlength Int) (cur)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (i <= min_index)) (PreH10 : (min_index < j)) (PreH11 : ((i + 1) <= j)) (PreH12 : (j <= n)) (PreH13 : (Permutation input cur)) (PreH14 : (increasing ((@sublist Int) ((0 : Int)) (i) (cur)))) (PreH15 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur) ((0 : Int))) <= ((@Znth Int) (q) (cur) ((0 : Int)))))) (PreH16 : (selection_minimum ((@sublist Int) (i) (j) (cur)) ((@Znth Int) (min_index) (cur) ((0 : Int))))) ,
  (increasing ((@sublist Int) ((0 : Int)) ((i + 1)) (cur)))

noncomputable def optimized_selection_sort_return_wit_1 : Prop :=
  (
forall (input : (List Int)) (a : Int) (n : Int) (cur : (List Int)) (i : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength Int) (cur)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (i < INT_MAX)) (PreH9 : (Permutation input cur)) (PreH10 : (increasing ((@sublist Int) ((0 : Int)) (i) (cur)))) (PreH11 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur) ((0 : Int))) <= ((@Znth Int) (q) (cur) ((0 : Int)))))) ,
  (intArray.full a n cur)
|--
  EX output : (List Int),
  “ (optimized_selection_sort_result input output) ”
  &&  (intArray.full a n output)
) ∨
(
forall (input : (List Int)) (n : Int) (cur : (List Int)) (i : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength Int) (cur)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (i < INT_MAX)) (PreH9 : (Permutation input cur)) (PreH10 : (increasing ((@sublist Int) ((0 : Int)) (i) (cur)))) (PreH11 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur) ((0 : Int))) <= ((@Znth Int) (q) (cur) ((0 : Int)))))) ,
  TT && emp 
|--
  “ (optimized_selection_sort_result input cur) ”
  &&  emp
)

noncomputable def optimized_selection_sort_return_wit_1_split_goal_1 : Prop :=
  forall (input : (List Int)) (n : Int) (cur : (List Int)) (i : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength Int) (cur)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (i < INT_MAX)) (PreH9 : (Permutation input cur)) (PreH10 : (increasing ((@sublist Int) ((0 : Int)) (i) (cur)))) (PreH11 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur) ((0 : Int))) <= ((@Znth Int) (q) (cur) ((0 : Int)))))) ,
  (optimized_selection_sort_result input cur)

noncomputable def optimized_selection_sort_partial_solve_wit_1 : Prop :=
  forall (input : (List Int)) (a : Int) (n : Int) (cur : (List Int)) (i : Int) (min_index : Int) (j : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength Int) (cur)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : ((i + 1) < n)) (PreH8 : (i <= min_index)) (PreH9 : (min_index < j)) (PreH10 : ((i + 1) <= j)) (PreH11 : (j <= n)) (PreH12 : (Permutation input cur)) (PreH13 : (increasing ((@sublist Int) ((0 : Int)) (i) (cur)))) (PreH14 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur) ((0 : Int))) <= ((@Znth Int) (q) (cur) ((0 : Int)))))) (PreH15 : (selection_minimum ((@sublist Int) (i) (j) (cur)) ((@Znth Int) (min_index) (cur) ((0 : Int))))) ,
  (intArray.full a n cur)
|--
  “ (j < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (((@Zlength Int) (cur)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ ((i + 1) < n) ” &&
  “ (i <= min_index) ” &&
  “ (min_index < j) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j <= n) ” &&
  “ (Permutation input cur) ” &&
  “ (increasing ((@sublist Int) ((0 : Int)) (i) (cur))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur) ((0 : Int))) <= ((@Znth Int) (q) (cur) ((0 : Int))))) ” &&
  “ (selection_minimum ((@sublist Int) (i) (j) (cur)) ((@Znth Int) (min_index) (cur) ((0 : Int)))) ”
  &&  (((a + (j * sizeof(INT)))) # Int |-> ((Znth j cur (0 : Int))))
  ** (intArray.missing_i a j (0 : Int) n cur)

noncomputable def optimized_selection_sort_partial_solve_wit_2 : Prop :=
  forall (input : (List Int)) (a : Int) (n : Int) (cur : (List Int)) (i : Int) (min_index : Int) (j : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength Int) (cur)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : ((i + 1) < n)) (PreH8 : (i <= min_index)) (PreH9 : (min_index < j)) (PreH10 : ((i + 1) <= j)) (PreH11 : (j <= n)) (PreH12 : (Permutation input cur)) (PreH13 : (increasing ((@sublist Int) ((0 : Int)) (i) (cur)))) (PreH14 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur) ((0 : Int))) <= ((@Znth Int) (q) (cur) ((0 : Int)))))) (PreH15 : (selection_minimum ((@sublist Int) (i) (j) (cur)) ((@Znth Int) (min_index) (cur) ((0 : Int))))) ,
  (intArray.full a n cur)
|--
  “ (j < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (((@Zlength Int) (cur)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ ((i + 1) < n) ” &&
  “ (i <= min_index) ” &&
  “ (min_index < j) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j <= n) ” &&
  “ (Permutation input cur) ” &&
  “ (increasing ((@sublist Int) ((0 : Int)) (i) (cur))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur) ((0 : Int))) <= ((@Znth Int) (q) (cur) ((0 : Int))))) ” &&
  “ (selection_minimum ((@sublist Int) (i) (j) (cur)) ((@Znth Int) (min_index) (cur) ((0 : Int)))) ”
  &&  (((a + (min_index * sizeof(INT)))) # Int |-> ((Znth min_index cur (0 : Int))))
  ** (intArray.missing_i a min_index (0 : Int) n cur)

noncomputable def optimized_selection_sort_partial_solve_wit_3 : Prop :=
  forall (input : (List Int)) (a : Int) (n : Int) (cur : (List Int)) (i : Int) (min_index : Int) (j : Int) ,
forall (PreH1 : (min_index ≠ i)) (PreH2 : (j >= n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((@Zlength Int) (input)) = n)) (PreH6 : (((@Zlength Int) (cur)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (i <= min_index)) (PreH10 : (min_index < j)) (PreH11 : ((i + 1) <= j)) (PreH12 : (j <= n)) (PreH13 : (Permutation input cur)) (PreH14 : (increasing ((@sublist Int) ((0 : Int)) (i) (cur)))) (PreH15 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur) ((0 : Int))) <= ((@Znth Int) (q) (cur) ((0 : Int)))))) (PreH16 : (selection_minimum ((@sublist Int) (i) (j) (cur)) ((@Znth Int) (min_index) (cur) ((0 : Int))))) ,
  (intArray.full a n cur)
|--
  “ (min_index ≠ i) ” &&
  “ (j >= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (((@Zlength Int) (cur)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ ((i + 1) < n) ” &&
  “ (i <= min_index) ” &&
  “ (min_index < j) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j <= n) ” &&
  “ (Permutation input cur) ” &&
  “ (increasing ((@sublist Int) ((0 : Int)) (i) (cur))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur) ((0 : Int))) <= ((@Znth Int) (q) (cur) ((0 : Int))))) ” &&
  “ (selection_minimum ((@sublist Int) (i) (j) (cur)) ((@Znth Int) (min_index) (cur) ((0 : Int)))) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i cur (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n cur)

noncomputable def optimized_selection_sort_partial_solve_wit_4 : Prop :=
  forall (input : (List Int)) (a : Int) (n : Int) (cur : (List Int)) (i : Int) (min_index : Int) (j : Int) ,
forall (PreH1 : (min_index ≠ i)) (PreH2 : (j >= n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((@Zlength Int) (input)) = n)) (PreH6 : (((@Zlength Int) (cur)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (i <= min_index)) (PreH10 : (min_index < j)) (PreH11 : ((i + 1) <= j)) (PreH12 : (j <= n)) (PreH13 : (Permutation input cur)) (PreH14 : (increasing ((@sublist Int) ((0 : Int)) (i) (cur)))) (PreH15 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur) ((0 : Int))) <= ((@Znth Int) (q) (cur) ((0 : Int)))))) (PreH16 : (selection_minimum ((@sublist Int) (i) (j) (cur)) ((@Znth Int) (min_index) (cur) ((0 : Int))))) ,
  (intArray.full a n cur)
|--
  “ (min_index ≠ i) ” &&
  “ (j >= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (((@Zlength Int) (cur)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ ((i + 1) < n) ” &&
  “ (i <= min_index) ” &&
  “ (min_index < j) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j <= n) ” &&
  “ (Permutation input cur) ” &&
  “ (increasing ((@sublist Int) ((0 : Int)) (i) (cur))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur) ((0 : Int))) <= ((@Znth Int) (q) (cur) ((0 : Int))))) ” &&
  “ (selection_minimum ((@sublist Int) (i) (j) (cur)) ((@Znth Int) (min_index) (cur) ((0 : Int)))) ”
  &&  (((a + (min_index * sizeof(INT)))) # Int |-> ((Znth min_index cur (0 : Int))))
  ** (intArray.missing_i a min_index (0 : Int) n cur)

noncomputable def optimized_selection_sort_partial_solve_wit_5 : Prop :=
  forall (input : (List Int)) (a : Int) (n : Int) (cur : (List Int)) (i : Int) (min_index : Int) (j : Int) ,
forall (PreH1 : (min_index ≠ i)) (PreH2 : (j >= n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((@Zlength Int) (input)) = n)) (PreH6 : (((@Zlength Int) (cur)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (i <= min_index)) (PreH10 : (min_index < j)) (PreH11 : ((i + 1) <= j)) (PreH12 : (j <= n)) (PreH13 : (Permutation input cur)) (PreH14 : (increasing ((@sublist Int) ((0 : Int)) (i) (cur)))) (PreH15 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur) ((0 : Int))) <= ((@Znth Int) (q) (cur) ((0 : Int)))))) (PreH16 : (selection_minimum ((@sublist Int) (i) (j) (cur)) ((@Znth Int) (min_index) (cur) ((0 : Int))))) ,
  (intArray.full a n cur)
|--
  “ (min_index ≠ i) ” &&
  “ (j >= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (((@Zlength Int) (cur)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ ((i + 1) < n) ” &&
  “ (i <= min_index) ” &&
  “ (min_index < j) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j <= n) ” &&
  “ (Permutation input cur) ” &&
  “ (increasing ((@sublist Int) ((0 : Int)) (i) (cur))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur) ((0 : Int))) <= ((@Znth Int) (q) (cur) ((0 : Int))))) ” &&
  “ (selection_minimum ((@sublist Int) (i) (j) (cur)) ((@Znth Int) (min_index) (cur) ((0 : Int)))) ”
  &&  (((a + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i a i (0 : Int) n cur)

noncomputable def optimized_selection_sort_partial_solve_wit_6 : Prop :=
  forall (input : (List Int)) (a : Int) (n : Int) (cur : (List Int)) (i : Int) (min_index : Int) (j : Int) ,
forall (PreH1 : (min_index ≠ i)) (PreH2 : (j >= n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((@Zlength Int) (input)) = n)) (PreH6 : (((@Zlength Int) (cur)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (i <= min_index)) (PreH10 : (min_index < j)) (PreH11 : ((i + 1) <= j)) (PreH12 : (j <= n)) (PreH13 : (Permutation input cur)) (PreH14 : (increasing ((@sublist Int) ((0 : Int)) (i) (cur)))) (PreH15 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur) ((0 : Int))) <= ((@Znth Int) (q) (cur) ((0 : Int)))))) (PreH16 : (selection_minimum ((@sublist Int) (i) (j) (cur)) ((@Znth Int) (min_index) (cur) ((0 : Int))))) ,
  (intArray.full a n ((@replace_Znth Int) (i) ((Znth min_index cur (0 : Int))) (cur)))
|--
  “ (min_index ≠ i) ” &&
  “ (j >= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (((@Zlength Int) (cur)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ ((i + 1) < n) ” &&
  “ (i <= min_index) ” &&
  “ (min_index < j) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j <= n) ” &&
  “ (Permutation input cur) ” &&
  “ (increasing ((@sublist Int) ((0 : Int)) (i) (cur))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (cur) ((0 : Int))) <= ((@Znth Int) (q) (cur) ((0 : Int))))) ” &&
  “ (selection_minimum ((@sublist Int) (i) (j) (cur)) ((@Znth Int) (min_index) (cur) ((0 : Int)))) ”
  &&  (((a + (min_index * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i a min_index (0 : Int) n ((@replace_Znth Int) (i) ((Znth min_index cur (0 : Int))) (cur)))


structure VC_Correct : Type where
  proof_of_optimized_selection_sort_safety_wit_1 : optimized_selection_sort_safety_wit_1
  proof_of_optimized_selection_sort_safety_wit_2 : optimized_selection_sort_safety_wit_2
  proof_of_optimized_selection_sort_safety_wit_3 : optimized_selection_sort_safety_wit_3
  proof_of_optimized_selection_sort_safety_wit_4 : optimized_selection_sort_safety_wit_4
  proof_of_optimized_selection_sort_safety_wit_5 : optimized_selection_sort_safety_wit_5
  proof_of_optimized_selection_sort_safety_wit_6 : optimized_selection_sort_safety_wit_6
  proof_of_optimized_selection_sort_safety_wit_7 : optimized_selection_sort_safety_wit_7
  proof_of_optimized_selection_sort_safety_wit_8 : optimized_selection_sort_safety_wit_8
  proof_of_optimized_selection_sort_safety_wit_9 : optimized_selection_sort_safety_wit_9
  proof_of_optimized_selection_sort_safety_wit_10 : optimized_selection_sort_safety_wit_10
  proof_of_optimized_selection_sort_safety_wit_11 : optimized_selection_sort_safety_wit_11
  proof_of_optimized_selection_sort_safety_wit_12 : optimized_selection_sort_safety_wit_12
  proof_of_optimized_selection_sort_safety_wit_13 : optimized_selection_sort_safety_wit_13
  proof_of_optimized_selection_sort_partial_solve_wit_1 : optimized_selection_sort_partial_solve_wit_1
  proof_of_optimized_selection_sort_partial_solve_wit_2 : optimized_selection_sort_partial_solve_wit_2
  proof_of_optimized_selection_sort_partial_solve_wit_3 : optimized_selection_sort_partial_solve_wit_3
  proof_of_optimized_selection_sort_partial_solve_wit_4 : optimized_selection_sort_partial_solve_wit_4
  proof_of_optimized_selection_sort_partial_solve_wit_5 : optimized_selection_sort_partial_solve_wit_5
  proof_of_optimized_selection_sort_partial_solve_wit_6 : optimized_selection_sort_partial_solve_wit_6
  proof_of_optimized_selection_sort_entail_wit_1 : optimized_selection_sort_entail_wit_1
  proof_of_optimized_selection_sort_entail_wit_2 : optimized_selection_sort_entail_wit_2
  proof_of_optimized_selection_sort_entail_wit_3_1 : optimized_selection_sort_entail_wit_3_1
  proof_of_optimized_selection_sort_entail_wit_3_2 : optimized_selection_sort_entail_wit_3_2
  proof_of_optimized_selection_sort_entail_wit_4_1 : optimized_selection_sort_entail_wit_4_1
  proof_of_optimized_selection_sort_entail_wit_4_2 : optimized_selection_sort_entail_wit_4_2
  proof_of_optimized_selection_sort_return_wit_1 : optimized_selection_sort_return_wit_1

end SimpleC.EE.LLM_bench.Algorithms.optimized_selection_sort.optimized_selection_sort_goal
