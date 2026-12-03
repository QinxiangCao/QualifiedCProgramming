import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Algorithms.subarray_sum_less_than_k.subarray_sum_less_than_k_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.subarray_sum_less_than_k.subarray_sum_less_than_k_goal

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

noncomputable def subarray_sum_less_than_k_safety_wit_1 : Prop :=
  forall (xs : (List Int)) (a : Int) (n : Int) (k : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 50000)) (PreH3 : ((0 : Int) <= k)) (PreH4 : (k <= 1000000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i xs (0 : Int))) ∧ ((Znth i xs (0 : Int)) <= 1000)))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.full a n xs)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def subarray_sum_less_than_k_safety_wit_2 : Prop :=
  forall (xs : (List Int)) (a : Int) (n : Int) (k : Int) ,
forall (PreH1 : (k <= 1)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k <= 1000000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i xs (0 : Int))) ∧ ((Znth i xs (0 : Int)) <= 1000)))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.full a n xs)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def subarray_sum_less_than_k_safety_wit_3 : Prop :=
  forall (xs : (List Int)) (a : Int) (n : Int) (k : Int) ,
forall (PreH1 : (k > 1)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k <= 1000000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i xs (0 : Int))) ∧ ((Znth i xs (0 : Int)) <= 1000)))) ,
  ((( &( "left" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.full a n xs)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def subarray_sum_less_than_k_safety_wit_4 : Prop :=
  forall (xs : (List Int)) (a : Int) (n : Int) (k : Int) ,
forall (PreH1 : (k > 1)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k <= 1000000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i xs (0 : Int))) ∧ ((Znth i xs (0 : Int)) <= 1000)))) ,
  ((( &( "total" ) )) # Int |->_)
  ** ((( &( "left" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.full a n xs)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def subarray_sum_less_than_k_safety_wit_5 : Prop :=
  forall (xs : (List Int)) (a : Int) (n : Int) (k : Int) ,
forall (PreH1 : (k > 1)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k <= 1000000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i xs (0 : Int))) ∧ ((Znth i xs (0 : Int)) <= 1000)))) ,
  ((( &( "count" ) )) # Int |->_)
  ** ((( &( "total" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "left" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.full a n xs)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def subarray_sum_less_than_k_safety_wit_6 : Prop :=
  forall (xs : (List Int)) (a : Int) (n : Int) (k : Int) ,
forall (PreH1 : (k > 1)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k <= 1000000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i xs (0 : Int))) ∧ ((Znth i xs (0 : Int)) <= 1000)))) ,
  ((( &( "right" ) )) # Int |->_)
  ** ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "total" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "left" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.full a n xs)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def subarray_sum_less_than_k_safety_wit_7 : Prop :=
  (
forall (xs : (List Int)) (a : Int) (n : Int) (k : Int) (left : Int) (right : Int) (total : Int) (count : Int) ,
forall (PreH1 : (right < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : (1 < k)) (PreH5 : (k <= 1000000)) (PreH6 : (((@Zlength Int) (xs)) = n)) (PreH7 : (SSKBounds xs)) (PreH8 : ((0 : Int) <= left)) (PreH9 : (left <= right)) (PreH10 : (right <= n)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total < k)) (PreH13 : ((0 : Int) <= count)) (PreH14 : ((2 * count) <= (right * (right + 1)))) (PreH15 : (count = (subarray_sum_count (((@sublist Int) ((0 : Int)) (right) (xs))) (k)))) (PreH16 : (SSKWindow xs k left right total)) ,
  (intArray.full a n xs)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "count" ) )) # Int |-> (count))
|--
  “ ((total + (Znth right xs (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (total + (Znth right xs (0 : Int)))) ”
) ∨
(
forall (xs : (List Int)) (a : Int) (n : Int) (k : Int) (left : Int) (right : Int) (total : Int) (count : Int) ,
forall (PreH1 : (right < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : (1 < k)) (PreH5 : (k <= 1000000)) (PreH6 : (((@Zlength Int) (xs)) = n)) (PreH7 : (SSKBounds xs)) (PreH8 : ((0 : Int) <= left)) (PreH9 : (left <= right)) (PreH10 : (right <= n)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total < k)) (PreH13 : ((0 : Int) <= count)) (PreH14 : ((2 * count) <= (right * (right + 1)))) (PreH15 : (count = (subarray_sum_count (((@sublist Int) ((0 : Int)) (right) (xs))) (k)))) (PreH16 : (SSKWindow xs k left right total)) ,
  (intArray.full a n xs)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "count" ) )) # Int |-> (count))
|--
  “ ((total + (Znth right xs (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (total + (Znth right xs (0 : Int)))) ”
)

noncomputable def subarray_sum_less_than_k_safety_wit_7_split_goal_1 : Prop :=
  forall (xs : (List Int)) (a : Int) (n : Int) (k : Int) (left : Int) (right : Int) (total : Int) (count : Int) ,
forall (PreH1 : (right < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : (1 < k)) (PreH5 : (k <= 1000000)) (PreH6 : (((@Zlength Int) (xs)) = n)) (PreH7 : (SSKBounds xs)) (PreH8 : ((0 : Int) <= left)) (PreH9 : (left <= right)) (PreH10 : (right <= n)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total < k)) (PreH13 : ((0 : Int) <= count)) (PreH14 : ((2 * count) <= (right * (right + 1)))) (PreH15 : (count = (subarray_sum_count (((@sublist Int) ((0 : Int)) (right) (xs))) (k)))) (PreH16 : (SSKWindow xs k left right total)) ,
  (intArray.full a n xs)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "count" ) )) # Int |-> (count))
|--
  “ ((total + (Znth right xs (0 : Int))) <= INT_MAX) ”

noncomputable def subarray_sum_less_than_k_safety_wit_7_split_goal_2 : Prop :=
  forall (xs : (List Int)) (a : Int) (n : Int) (k : Int) (left : Int) (right : Int) (total : Int) (count : Int) ,
forall (PreH1 : (right < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : (1 < k)) (PreH5 : (k <= 1000000)) (PreH6 : (((@Zlength Int) (xs)) = n)) (PreH7 : (SSKBounds xs)) (PreH8 : ((0 : Int) <= left)) (PreH9 : (left <= right)) (PreH10 : (right <= n)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total < k)) (PreH13 : ((0 : Int) <= count)) (PreH14 : ((2 * count) <= (right * (right + 1)))) (PreH15 : (count = (subarray_sum_count (((@sublist Int) ((0 : Int)) (right) (xs))) (k)))) (PreH16 : (SSKWindow xs k left right total)) ,
  (intArray.full a n xs)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "count" ) )) # Int |-> (count))
|--
  “ ((INT_MIN) <= (total + (Znth right xs (0 : Int)))) ”

noncomputable def subarray_sum_less_than_k_safety_wit_8 : Prop :=
  (
forall (xs : (List Int)) (a : Int) (n : Int) (k : Int) (right : Int) (left : Int) (total : Int) (count : Int) ,
forall (PreH1 : (total >= k)) (PreH2 : (left <= right)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 50000)) (PreH5 : (1 < k)) (PreH6 : (k <= 1000000)) (PreH7 : (((@Zlength Int) (xs)) = n)) (PreH8 : (SSKBounds xs)) (PreH9 : ((0 : Int) <= right)) (PreH10 : (right < n)) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= (right + 1))) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= 1001000)) (PreH15 : ((0 : Int) <= count)) (PreH16 : ((2 * count) <= (right * (right + 1)))) (PreH17 : (count = (subarray_sum_count (((@sublist Int) ((0 : Int)) (right) (xs))) (k)))) (PreH18 : (SSKWindow xs k left (right + 1) total)) ,
  (intArray.full a n xs)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "count" ) )) # Int |-> (count))
|--
  “ ((total - (Znth left xs (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (total - (Znth left xs (0 : Int)))) ”
) ∨
(
forall (xs : (List Int)) (a : Int) (n : Int) (k : Int) (right : Int) (left : Int) (total : Int) (count : Int) ,
forall (PreH1 : (total >= k)) (PreH2 : (left <= right)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 50000)) (PreH5 : (1 < k)) (PreH6 : (k <= 1000000)) (PreH7 : (((@Zlength Int) (xs)) = n)) (PreH8 : (SSKBounds xs)) (PreH9 : ((0 : Int) <= right)) (PreH10 : (right < n)) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= (right + 1))) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= 1001000)) (PreH15 : ((0 : Int) <= count)) (PreH16 : ((2 * count) <= (right * (right + 1)))) (PreH17 : (count = (subarray_sum_count (((@sublist Int) ((0 : Int)) (right) (xs))) (k)))) (PreH18 : (SSKWindow xs k left (right + 1) total)) ,
  (intArray.full a n xs)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "count" ) )) # Int |-> (count))
|--
  “ ((total - (Znth left xs (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (total - (Znth left xs (0 : Int)))) ”
)

noncomputable def subarray_sum_less_than_k_safety_wit_8_split_goal_1 : Prop :=
  forall (xs : (List Int)) (a : Int) (n : Int) (k : Int) (right : Int) (left : Int) (total : Int) (count : Int) ,
forall (PreH1 : (total >= k)) (PreH2 : (left <= right)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 50000)) (PreH5 : (1 < k)) (PreH6 : (k <= 1000000)) (PreH7 : (((@Zlength Int) (xs)) = n)) (PreH8 : (SSKBounds xs)) (PreH9 : ((0 : Int) <= right)) (PreH10 : (right < n)) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= (right + 1))) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= 1001000)) (PreH15 : ((0 : Int) <= count)) (PreH16 : ((2 * count) <= (right * (right + 1)))) (PreH17 : (count = (subarray_sum_count (((@sublist Int) ((0 : Int)) (right) (xs))) (k)))) (PreH18 : (SSKWindow xs k left (right + 1) total)) ,
  (intArray.full a n xs)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "count" ) )) # Int |-> (count))
|--
  “ ((total - (Znth left xs (0 : Int))) <= INT_MAX) ”

noncomputable def subarray_sum_less_than_k_safety_wit_8_split_goal_2 : Prop :=
  forall (xs : (List Int)) (a : Int) (n : Int) (k : Int) (right : Int) (left : Int) (total : Int) (count : Int) ,
forall (PreH1 : (total >= k)) (PreH2 : (left <= right)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 50000)) (PreH5 : (1 < k)) (PreH6 : (k <= 1000000)) (PreH7 : (((@Zlength Int) (xs)) = n)) (PreH8 : (SSKBounds xs)) (PreH9 : ((0 : Int) <= right)) (PreH10 : (right < n)) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= (right + 1))) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= 1001000)) (PreH15 : ((0 : Int) <= count)) (PreH16 : ((2 * count) <= (right * (right + 1)))) (PreH17 : (count = (subarray_sum_count (((@sublist Int) ((0 : Int)) (right) (xs))) (k)))) (PreH18 : (SSKWindow xs k left (right + 1) total)) ,
  (intArray.full a n xs)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "count" ) )) # Int |-> (count))
|--
  “ ((INT_MIN) <= (total - (Znth left xs (0 : Int)))) ”

noncomputable def subarray_sum_less_than_k_safety_wit_9 : Prop :=
  forall (xs : (List Int)) (a : Int) (n : Int) (k : Int) (right : Int) (left : Int) (total : Int) (count : Int) ,
forall (PreH1 : (total >= k)) (PreH2 : (left <= right)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 50000)) (PreH5 : (1 < k)) (PreH6 : (k <= 1000000)) (PreH7 : (((@Zlength Int) (xs)) = n)) (PreH8 : (SSKBounds xs)) (PreH9 : ((0 : Int) <= right)) (PreH10 : (right < n)) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= (right + 1))) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= 1001000)) (PreH15 : ((0 : Int) <= count)) (PreH16 : ((2 * count) <= (right * (right + 1)))) (PreH17 : (count = (subarray_sum_count (((@sublist Int) ((0 : Int)) (right) (xs))) (k)))) (PreH18 : (SSKWindow xs k left (right + 1) total)) ,
  (intArray.full a n xs)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "total" ) )) # Int |-> ((total - (Znth left xs (0 : Int)))))
  ** ((( &( "count" ) )) # Int |-> (count))
|--
  “ ((left + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (left + 1)) ”

noncomputable def subarray_sum_less_than_k_safety_wit_10 : Prop :=
  forall (xs : (List Int)) (a : Int) (n : Int) (k : Int) (right : Int) (left : Int) (total : Int) (count : Int) ,
forall (PreH1 : (left > right)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : (1 < k)) (PreH5 : (k <= 1000000)) (PreH6 : (((@Zlength Int) (xs)) = n)) (PreH7 : (SSKBounds xs)) (PreH8 : ((0 : Int) <= right)) (PreH9 : (right < n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= (right + 1))) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 1001000)) (PreH14 : ((0 : Int) <= count)) (PreH15 : ((2 * count) <= (right * (right + 1)))) (PreH16 : (count = (subarray_sum_count (((@sublist Int) ((0 : Int)) (right) (xs))) (k)))) (PreH17 : (SSKWindow xs k left (right + 1) total)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full a n xs)
|--
  “ ((count + ((right - left) + 1)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (count + ((right - left) + 1))) ”

noncomputable def subarray_sum_less_than_k_safety_wit_11 : Prop :=
  forall (xs : (List Int)) (a : Int) (n : Int) (k : Int) (right : Int) (left : Int) (total : Int) (count : Int) ,
forall (PreH1 : (left > right)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : (1 < k)) (PreH5 : (k <= 1000000)) (PreH6 : (((@Zlength Int) (xs)) = n)) (PreH7 : (SSKBounds xs)) (PreH8 : ((0 : Int) <= right)) (PreH9 : (right < n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= (right + 1))) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 1001000)) (PreH14 : ((0 : Int) <= count)) (PreH15 : ((2 * count) <= (right * (right + 1)))) (PreH16 : (count = (subarray_sum_count (((@sublist Int) ((0 : Int)) (right) (xs))) (k)))) (PreH17 : (SSKWindow xs k left (right + 1) total)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full a n xs)
|--
  “ (((right - left) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((right - left) + 1)) ”

noncomputable def subarray_sum_less_than_k_safety_wit_12 : Prop :=
  forall (xs : (List Int)) (a : Int) (n : Int) (k : Int) (right : Int) (left : Int) (total : Int) (count : Int) ,
forall (PreH1 : (left > right)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : (1 < k)) (PreH5 : (k <= 1000000)) (PreH6 : (((@Zlength Int) (xs)) = n)) (PreH7 : (SSKBounds xs)) (PreH8 : ((0 : Int) <= right)) (PreH9 : (right < n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= (right + 1))) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 1001000)) (PreH14 : ((0 : Int) <= count)) (PreH15 : ((2 * count) <= (right * (right + 1)))) (PreH16 : (count = (subarray_sum_count (((@sublist Int) ((0 : Int)) (right) (xs))) (k)))) (PreH17 : (SSKWindow xs k left (right + 1) total)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full a n xs)
|--
  “ ((right - left) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (right - left)) ”

noncomputable def subarray_sum_less_than_k_safety_wit_13 : Prop :=
  forall (xs : (List Int)) (a : Int) (n : Int) (k : Int) (right : Int) (left : Int) (total : Int) (count : Int) ,
forall (PreH1 : (left > right)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : (1 < k)) (PreH5 : (k <= 1000000)) (PreH6 : (((@Zlength Int) (xs)) = n)) (PreH7 : (SSKBounds xs)) (PreH8 : ((0 : Int) <= right)) (PreH9 : (right < n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= (right + 1))) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 1001000)) (PreH14 : ((0 : Int) <= count)) (PreH15 : ((2 * count) <= (right * (right + 1)))) (PreH16 : (count = (subarray_sum_count (((@sublist Int) ((0 : Int)) (right) (xs))) (k)))) (PreH17 : (SSKWindow xs k left (right + 1) total)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full a n xs)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def subarray_sum_less_than_k_safety_wit_14 : Prop :=
  forall (xs : (List Int)) (a : Int) (n : Int) (k : Int) (right : Int) (left : Int) (total : Int) (count : Int) ,
forall (PreH1 : (total < k)) (PreH2 : (left <= right)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 50000)) (PreH5 : (1 < k)) (PreH6 : (k <= 1000000)) (PreH7 : (((@Zlength Int) (xs)) = n)) (PreH8 : (SSKBounds xs)) (PreH9 : ((0 : Int) <= right)) (PreH10 : (right < n)) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= (right + 1))) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= 1001000)) (PreH15 : ((0 : Int) <= count)) (PreH16 : ((2 * count) <= (right * (right + 1)))) (PreH17 : (count = (subarray_sum_count (((@sublist Int) ((0 : Int)) (right) (xs))) (k)))) (PreH18 : (SSKWindow xs k left (right + 1) total)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full a n xs)
|--
  “ ((count + ((right - left) + 1)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (count + ((right - left) + 1))) ”

noncomputable def subarray_sum_less_than_k_safety_wit_15 : Prop :=
  forall (xs : (List Int)) (a : Int) (n : Int) (k : Int) (right : Int) (left : Int) (total : Int) (count : Int) ,
forall (PreH1 : (total < k)) (PreH2 : (left <= right)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 50000)) (PreH5 : (1 < k)) (PreH6 : (k <= 1000000)) (PreH7 : (((@Zlength Int) (xs)) = n)) (PreH8 : (SSKBounds xs)) (PreH9 : ((0 : Int) <= right)) (PreH10 : (right < n)) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= (right + 1))) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= 1001000)) (PreH15 : ((0 : Int) <= count)) (PreH16 : ((2 * count) <= (right * (right + 1)))) (PreH17 : (count = (subarray_sum_count (((@sublist Int) ((0 : Int)) (right) (xs))) (k)))) (PreH18 : (SSKWindow xs k left (right + 1) total)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full a n xs)
|--
  “ (((right - left) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((right - left) + 1)) ”

noncomputable def subarray_sum_less_than_k_safety_wit_16 : Prop :=
  forall (xs : (List Int)) (a : Int) (n : Int) (k : Int) (right : Int) (left : Int) (total : Int) (count : Int) ,
forall (PreH1 : (total < k)) (PreH2 : (left <= right)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 50000)) (PreH5 : (1 < k)) (PreH6 : (k <= 1000000)) (PreH7 : (((@Zlength Int) (xs)) = n)) (PreH8 : (SSKBounds xs)) (PreH9 : ((0 : Int) <= right)) (PreH10 : (right < n)) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= (right + 1))) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= 1001000)) (PreH15 : ((0 : Int) <= count)) (PreH16 : ((2 * count) <= (right * (right + 1)))) (PreH17 : (count = (subarray_sum_count (((@sublist Int) ((0 : Int)) (right) (xs))) (k)))) (PreH18 : (SSKWindow xs k left (right + 1) total)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full a n xs)
|--
  “ ((right - left) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (right - left)) ”

noncomputable def subarray_sum_less_than_k_safety_wit_17 : Prop :=
  forall (xs : (List Int)) (a : Int) (n : Int) (k : Int) (right : Int) (left : Int) (total : Int) (count : Int) ,
forall (PreH1 : (total < k)) (PreH2 : (left <= right)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 50000)) (PreH5 : (1 < k)) (PreH6 : (k <= 1000000)) (PreH7 : (((@Zlength Int) (xs)) = n)) (PreH8 : (SSKBounds xs)) (PreH9 : ((0 : Int) <= right)) (PreH10 : (right < n)) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= (right + 1))) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= 1001000)) (PreH15 : ((0 : Int) <= count)) (PreH16 : ((2 * count) <= (right * (right + 1)))) (PreH17 : (count = (subarray_sum_count (((@sublist Int) ((0 : Int)) (right) (xs))) (k)))) (PreH18 : (SSKWindow xs k left (right + 1) total)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full a n xs)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def subarray_sum_less_than_k_safety_wit_18 : Prop :=
  forall (xs : (List Int)) (a : Int) (n : Int) (k : Int) (right : Int) (left : Int) (total : Int) (count : Int) ,
forall (PreH1 : (left > right)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : (1 < k)) (PreH5 : (k <= 1000000)) (PreH6 : (((@Zlength Int) (xs)) = n)) (PreH7 : (SSKBounds xs)) (PreH8 : ((0 : Int) <= right)) (PreH9 : (right < n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= (right + 1))) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 1001000)) (PreH14 : ((0 : Int) <= count)) (PreH15 : ((2 * count) <= (right * (right + 1)))) (PreH16 : (count = (subarray_sum_count (((@sublist Int) ((0 : Int)) (right) (xs))) (k)))) (PreH17 : (SSKWindow xs k left (right + 1) total)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "count" ) )) # Int |-> ((count + ((right - left) + 1))))
  ** (intArray.full a n xs)
|--
  “ ((right + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (right + 1)) ”

noncomputable def subarray_sum_less_than_k_safety_wit_19 : Prop :=
  forall (xs : (List Int)) (a : Int) (n : Int) (k : Int) (right : Int) (left : Int) (total : Int) (count : Int) ,
forall (PreH1 : (total < k)) (PreH2 : (left <= right)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 50000)) (PreH5 : (1 < k)) (PreH6 : (k <= 1000000)) (PreH7 : (((@Zlength Int) (xs)) = n)) (PreH8 : (SSKBounds xs)) (PreH9 : ((0 : Int) <= right)) (PreH10 : (right < n)) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= (right + 1))) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= 1001000)) (PreH15 : ((0 : Int) <= count)) (PreH16 : ((2 * count) <= (right * (right + 1)))) (PreH17 : (count = (subarray_sum_count (((@sublist Int) ((0 : Int)) (right) (xs))) (k)))) (PreH18 : (SSKWindow xs k left (right + 1) total)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "count" ) )) # Int |-> ((count + ((right - left) + 1))))
  ** (intArray.full a n xs)
|--
  “ ((right + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (right + 1)) ”

noncomputable def subarray_sum_less_than_k_entail_wit_1 : Prop :=
  (
forall (xs : (List Int)) (a : Int) (n : Int) (k : Int) ,
forall (PreH1 : (k > 1)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k <= 1000000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i xs (0 : Int))) ∧ ((Znth i xs (0 : Int)) <= 1000)))) ,
  (intArray.full a n xs)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ (1 < k) ” &&
  “ (k <= 1000000) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (SSKBounds xs) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < k) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((2 * (0 : Int)) <= ((0 : Int) * ((0 : Int) + 1))) ” &&
  “ ((0 : Int) = (subarray_sum_count (((@sublist Int) ((0 : Int)) ((0 : Int)) (xs))) (k))) ” &&
  “ (SSKWindow xs k (0 : Int) (0 : Int) (0 : Int)) ”
  &&  (intArray.full a n xs)
) ∨
(
forall (xs : (List Int)) (n : Int) (k : Int) ,
forall (PreH1 : (k > 1)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k <= 1000000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i xs (0 : Int))) ∧ ((Znth i xs (0 : Int)) <= 1000)))) ,
  TT && emp 
|--
  “ (SSKWindow xs k (0 : Int) (0 : Int) (0 : Int)) ” &&
  “ ((0 : Int) = (subarray_sum_count (((@sublist Int) ((0 : Int)) ((0 : Int)) (xs))) (k))) ” &&
  “ (SSKBounds xs) ” &&
  “ (((@Zlength Int) (xs)) = n) ”
  &&  emp
)

noncomputable def subarray_sum_less_than_k_entail_wit_1_split_goal_1 : Prop :=
  forall (xs : (List Int)) (n : Int) (k : Int) ,
forall (PreH1 : (k > 1)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k <= 1000000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i xs (0 : Int))) ∧ ((Znth i xs (0 : Int)) <= 1000)))) ,
  (SSKWindow xs k (0 : Int) (0 : Int) (0 : Int))

noncomputable def subarray_sum_less_than_k_entail_wit_1_split_goal_2 : Prop :=
  forall (xs : (List Int)) (n : Int) (k : Int) ,
forall (PreH1 : (k > 1)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k <= 1000000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i xs (0 : Int))) ∧ ((Znth i xs (0 : Int)) <= 1000)))) ,
  ((0 : Int) = (subarray_sum_count (((@sublist Int) ((0 : Int)) ((0 : Int)) (xs))) (k)))

noncomputable def subarray_sum_less_than_k_entail_wit_1_split_goal_3 : Prop :=
  forall (xs : (List Int)) (n : Int) (k : Int) ,
forall (PreH1 : (k > 1)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k <= 1000000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i xs (0 : Int))) ∧ ((Znth i xs (0 : Int)) <= 1000)))) ,
  (SSKBounds xs)

noncomputable def subarray_sum_less_than_k_entail_wit_1_split_goal_4 : Prop :=
  forall (xs : (List Int)) (n : Int) (k : Int) ,
forall (PreH1 : (k > 1)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k <= 1000000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i xs (0 : Int))) ∧ ((Znth i xs (0 : Int)) <= 1000)))) ,
  (((@Zlength Int) (xs)) = n)

noncomputable def subarray_sum_less_than_k_entail_wit_2 : Prop :=
  (
forall (xs : (List Int)) (a : Int) (n : Int) (k : Int) (left : Int) (right : Int) (total : Int) (count : Int) ,
forall (PreH1 : (right < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : (1 < k)) (PreH5 : (k <= 1000000)) (PreH6 : (((@Zlength Int) (xs)) = n)) (PreH7 : (SSKBounds xs)) (PreH8 : ((0 : Int) <= left)) (PreH9 : (left <= right)) (PreH10 : (right <= n)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total < k)) (PreH13 : ((0 : Int) <= count)) (PreH14 : ((2 * count) <= (right * (right + 1)))) (PreH15 : (count = (subarray_sum_count (((@sublist Int) ((0 : Int)) (right) (xs))) (k)))) (PreH16 : (SSKWindow xs k left right total)) ,
  (intArray.full a n xs)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ (1 < k) ” &&
  “ (k <= 1000000) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (SSKBounds xs) ” &&
  “ ((0 : Int) <= right) ” &&
  “ (right < n) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= (right + 1)) ” &&
  “ ((0 : Int) <= (total + (Znth right xs (0 : Int)))) ” &&
  “ ((total + (Znth right xs (0 : Int))) <= 1001000) ” &&
  “ ((0 : Int) <= count) ” &&
  “ ((2 * count) <= (right * (right + 1))) ” &&
  “ (count = (subarray_sum_count (((@sublist Int) ((0 : Int)) (right) (xs))) (k))) ” &&
  “ (SSKWindow xs k left (right + 1) (total + (Znth right xs (0 : Int)))) ”
  &&  (intArray.full a n xs)
) ∨
(
forall (xs : (List Int)) (n : Int) (k : Int) (left : Int) (right : Int) (total : Int) (count : Int) ,
forall (PreH1 : (right < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : (1 < k)) (PreH5 : (k <= 1000000)) (PreH6 : (((@Zlength Int) (xs)) = n)) (PreH7 : (SSKBounds xs)) (PreH8 : ((0 : Int) <= left)) (PreH9 : (left <= right)) (PreH10 : (right <= n)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total < k)) (PreH13 : ((0 : Int) <= count)) (PreH14 : ((2 * count) <= (right * (right + 1)))) (PreH15 : (count = (subarray_sum_count (((@sublist Int) ((0 : Int)) (right) (xs))) (k)))) (PreH16 : (SSKWindow xs k left right total)) ,
  TT && emp 
|--
  “ (SSKWindow xs k left (right + 1) (total + (Znth right xs (0 : Int)))) ” &&
  “ ((total + (Znth right xs (0 : Int))) <= 1001000) ” &&
  “ ((0 : Int) <= (total + (Znth right xs (0 : Int)))) ”
  &&  emp
)

noncomputable def subarray_sum_less_than_k_entail_wit_2_split_goal_1 : Prop :=
  forall (xs : (List Int)) (n : Int) (k : Int) (left : Int) (right : Int) (total : Int) (count : Int) ,
forall (PreH1 : (right < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : (1 < k)) (PreH5 : (k <= 1000000)) (PreH6 : (((@Zlength Int) (xs)) = n)) (PreH7 : (SSKBounds xs)) (PreH8 : ((0 : Int) <= left)) (PreH9 : (left <= right)) (PreH10 : (right <= n)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total < k)) (PreH13 : ((0 : Int) <= count)) (PreH14 : ((2 * count) <= (right * (right + 1)))) (PreH15 : (count = (subarray_sum_count (((@sublist Int) ((0 : Int)) (right) (xs))) (k)))) (PreH16 : (SSKWindow xs k left right total)) ,
  (SSKWindow xs k left (right + 1) (total + (Znth right xs (0 : Int))))

noncomputable def subarray_sum_less_than_k_entail_wit_2_split_goal_2 : Prop :=
  forall (xs : (List Int)) (n : Int) (k : Int) (left : Int) (right : Int) (total : Int) (count : Int) ,
forall (PreH1 : (right < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : (1 < k)) (PreH5 : (k <= 1000000)) (PreH6 : (((@Zlength Int) (xs)) = n)) (PreH7 : (SSKBounds xs)) (PreH8 : ((0 : Int) <= left)) (PreH9 : (left <= right)) (PreH10 : (right <= n)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total < k)) (PreH13 : ((0 : Int) <= count)) (PreH14 : ((2 * count) <= (right * (right + 1)))) (PreH15 : (count = (subarray_sum_count (((@sublist Int) ((0 : Int)) (right) (xs))) (k)))) (PreH16 : (SSKWindow xs k left right total)) ,
  ((total + (Znth right xs (0 : Int))) <= 1001000)

noncomputable def subarray_sum_less_than_k_entail_wit_2_split_goal_3 : Prop :=
  forall (xs : (List Int)) (n : Int) (k : Int) (left : Int) (right : Int) (total : Int) (count : Int) ,
forall (PreH1 : (right < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : (1 < k)) (PreH5 : (k <= 1000000)) (PreH6 : (((@Zlength Int) (xs)) = n)) (PreH7 : (SSKBounds xs)) (PreH8 : ((0 : Int) <= left)) (PreH9 : (left <= right)) (PreH10 : (right <= n)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total < k)) (PreH13 : ((0 : Int) <= count)) (PreH14 : ((2 * count) <= (right * (right + 1)))) (PreH15 : (count = (subarray_sum_count (((@sublist Int) ((0 : Int)) (right) (xs))) (k)))) (PreH16 : (SSKWindow xs k left right total)) ,
  ((0 : Int) <= (total + (Znth right xs (0 : Int))))

noncomputable def subarray_sum_less_than_k_entail_wit_3 : Prop :=
  (
forall (xs : (List Int)) (a : Int) (n : Int) (k : Int) (right : Int) (left : Int) (total : Int) (count : Int) ,
forall (PreH1 : (total >= k)) (PreH2 : (left <= right)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 50000)) (PreH5 : (1 < k)) (PreH6 : (k <= 1000000)) (PreH7 : (((@Zlength Int) (xs)) = n)) (PreH8 : (SSKBounds xs)) (PreH9 : ((0 : Int) <= right)) (PreH10 : (right < n)) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= (right + 1))) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= 1001000)) (PreH15 : ((0 : Int) <= count)) (PreH16 : ((2 * count) <= (right * (right + 1)))) (PreH17 : (count = (subarray_sum_count (((@sublist Int) ((0 : Int)) (right) (xs))) (k)))) (PreH18 : (SSKWindow xs k left (right + 1) total)) ,
  (intArray.full a n xs)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ (1 < k) ” &&
  “ (k <= 1000000) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (SSKBounds xs) ” &&
  “ ((0 : Int) <= right) ” &&
  “ (right < n) ” &&
  “ ((0 : Int) <= (left + 1)) ” &&
  “ ((left + 1) <= (right + 1)) ” &&
  “ ((0 : Int) <= (total - (Znth left xs (0 : Int)))) ” &&
  “ ((total - (Znth left xs (0 : Int))) <= 1001000) ” &&
  “ ((0 : Int) <= count) ” &&
  “ ((2 * count) <= (right * (right + 1))) ” &&
  “ (count = (subarray_sum_count (((@sublist Int) ((0 : Int)) (right) (xs))) (k))) ” &&
  “ (SSKWindow xs k (left + 1) (right + 1) (total - (Znth left xs (0 : Int)))) ”
  &&  (intArray.full a n xs)
) ∨
(
forall (xs : (List Int)) (n : Int) (k : Int) (right : Int) (left : Int) (total : Int) (count : Int) ,
forall (PreH1 : (total >= k)) (PreH2 : (left <= right)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 50000)) (PreH5 : (1 < k)) (PreH6 : (k <= 1000000)) (PreH7 : (((@Zlength Int) (xs)) = n)) (PreH8 : (SSKBounds xs)) (PreH9 : ((0 : Int) <= right)) (PreH10 : (right < n)) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= (right + 1))) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= 1001000)) (PreH15 : ((0 : Int) <= count)) (PreH16 : ((2 * count) <= (right * (right + 1)))) (PreH17 : (count = (subarray_sum_count (((@sublist Int) ((0 : Int)) (right) (xs))) (k)))) (PreH18 : (SSKWindow xs k left (right + 1) total)) ,
  TT && emp 
|--
  “ (SSKWindow xs k (left + 1) (right + 1) (total - (Znth left xs (0 : Int)))) ” &&
  “ ((total - (Znth left xs (0 : Int))) <= 1001000) ” &&
  “ ((0 : Int) <= (total - (Znth left xs (0 : Int)))) ”
  &&  emp
)

noncomputable def subarray_sum_less_than_k_entail_wit_3_split_goal_1 : Prop :=
  forall (xs : (List Int)) (n : Int) (k : Int) (right : Int) (left : Int) (total : Int) (count : Int) ,
forall (PreH1 : (total >= k)) (PreH2 : (left <= right)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 50000)) (PreH5 : (1 < k)) (PreH6 : (k <= 1000000)) (PreH7 : (((@Zlength Int) (xs)) = n)) (PreH8 : (SSKBounds xs)) (PreH9 : ((0 : Int) <= right)) (PreH10 : (right < n)) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= (right + 1))) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= 1001000)) (PreH15 : ((0 : Int) <= count)) (PreH16 : ((2 * count) <= (right * (right + 1)))) (PreH17 : (count = (subarray_sum_count (((@sublist Int) ((0 : Int)) (right) (xs))) (k)))) (PreH18 : (SSKWindow xs k left (right + 1) total)) ,
  (SSKWindow xs k (left + 1) (right + 1) (total - (Znth left xs (0 : Int))))

noncomputable def subarray_sum_less_than_k_entail_wit_3_split_goal_2 : Prop :=
  forall (xs : (List Int)) (n : Int) (k : Int) (right : Int) (left : Int) (total : Int) (count : Int) ,
forall (PreH1 : (total >= k)) (PreH2 : (left <= right)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 50000)) (PreH5 : (1 < k)) (PreH6 : (k <= 1000000)) (PreH7 : (((@Zlength Int) (xs)) = n)) (PreH8 : (SSKBounds xs)) (PreH9 : ((0 : Int) <= right)) (PreH10 : (right < n)) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= (right + 1))) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= 1001000)) (PreH15 : ((0 : Int) <= count)) (PreH16 : ((2 * count) <= (right * (right + 1)))) (PreH17 : (count = (subarray_sum_count (((@sublist Int) ((0 : Int)) (right) (xs))) (k)))) (PreH18 : (SSKWindow xs k left (right + 1) total)) ,
  ((total - (Znth left xs (0 : Int))) <= 1001000)

noncomputable def subarray_sum_less_than_k_entail_wit_3_split_goal_3 : Prop :=
  forall (xs : (List Int)) (n : Int) (k : Int) (right : Int) (left : Int) (total : Int) (count : Int) ,
forall (PreH1 : (total >= k)) (PreH2 : (left <= right)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 50000)) (PreH5 : (1 < k)) (PreH6 : (k <= 1000000)) (PreH7 : (((@Zlength Int) (xs)) = n)) (PreH8 : (SSKBounds xs)) (PreH9 : ((0 : Int) <= right)) (PreH10 : (right < n)) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= (right + 1))) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= 1001000)) (PreH15 : ((0 : Int) <= count)) (PreH16 : ((2 * count) <= (right * (right + 1)))) (PreH17 : (count = (subarray_sum_count (((@sublist Int) ((0 : Int)) (right) (xs))) (k)))) (PreH18 : (SSKWindow xs k left (right + 1) total)) ,
  ((0 : Int) <= (total - (Znth left xs (0 : Int))))

noncomputable def subarray_sum_less_than_k_entail_wit_4_1 : Prop :=
  (
forall (xs : (List Int)) (a : Int) (n : Int) (k : Int) (right : Int) (left : Int) (total : Int) (count : Int) ,
forall (PreH1 : (left > right)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : (1 < k)) (PreH5 : (k <= 1000000)) (PreH6 : (((@Zlength Int) (xs)) = n)) (PreH7 : (SSKBounds xs)) (PreH8 : ((0 : Int) <= right)) (PreH9 : (right < n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= (right + 1))) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 1001000)) (PreH14 : ((0 : Int) <= count)) (PreH15 : ((2 * count) <= (right * (right + 1)))) (PreH16 : (count = (subarray_sum_count (((@sublist Int) ((0 : Int)) (right) (xs))) (k)))) (PreH17 : (SSKWindow xs k left (right + 1) total)) ,
  (intArray.full a n xs)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ (1 < k) ” &&
  “ (k <= 1000000) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (SSKBounds xs) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= (right + 1)) ” &&
  “ ((right + 1) <= n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total < k) ” &&
  “ ((0 : Int) <= (count + ((right - left) + 1))) ” &&
  “ ((2 * (count + ((right - left) + 1))) <= ((right + 1) * ((right + 1) + 1))) ” &&
  “ ((count + ((right - left) + 1)) = (subarray_sum_count (((@sublist Int) ((0 : Int)) ((right + 1)) (xs))) (k))) ” &&
  “ (SSKWindow xs k left (right + 1) total) ”
  &&  (intArray.full a n xs)
) ∨
(
forall (xs : (List Int)) (n : Int) (k : Int) (right : Int) (left : Int) (total : Int) (count : Int) ,
forall (PreH1 : (left > right)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : (1 < k)) (PreH5 : (k <= 1000000)) (PreH6 : (((@Zlength Int) (xs)) = n)) (PreH7 : (SSKBounds xs)) (PreH8 : ((0 : Int) <= right)) (PreH9 : (right < n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= (right + 1))) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 1001000)) (PreH14 : ((0 : Int) <= count)) (PreH15 : ((2 * count) <= (right * (right + 1)))) (PreH16 : (count = (subarray_sum_count (((@sublist Int) ((0 : Int)) (right) (xs))) (k)))) (PreH17 : (SSKWindow xs k left (right + 1) total)) ,
  TT && emp 
|--
  “ ((count + ((right - left) + 1)) = (subarray_sum_count (((@sublist Int) ((0 : Int)) ((right + 1)) (xs))) (k))) ” &&
  “ ((2 * (count + ((right - left) + 1))) <= ((right + 1) * ((right + 1) + 1))) ” &&
  “ (total < k) ”
  &&  emp
)

noncomputable def subarray_sum_less_than_k_entail_wit_4_1_split_goal_1 : Prop :=
  forall (xs : (List Int)) (n : Int) (k : Int) (right : Int) (left : Int) (total : Int) (count : Int) ,
forall (PreH1 : (left > right)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : (1 < k)) (PreH5 : (k <= 1000000)) (PreH6 : (((@Zlength Int) (xs)) = n)) (PreH7 : (SSKBounds xs)) (PreH8 : ((0 : Int) <= right)) (PreH9 : (right < n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= (right + 1))) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 1001000)) (PreH14 : ((0 : Int) <= count)) (PreH15 : ((2 * count) <= (right * (right + 1)))) (PreH16 : (count = (subarray_sum_count (((@sublist Int) ((0 : Int)) (right) (xs))) (k)))) (PreH17 : (SSKWindow xs k left (right + 1) total)) ,
  ((count + ((right - left) + 1)) = (subarray_sum_count (((@sublist Int) ((0 : Int)) ((right + 1)) (xs))) (k)))

noncomputable def subarray_sum_less_than_k_entail_wit_4_1_split_goal_2 : Prop :=
  forall (xs : (List Int)) (n : Int) (k : Int) (right : Int) (left : Int) (total : Int) (count : Int) ,
forall (PreH1 : (left > right)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : (1 < k)) (PreH5 : (k <= 1000000)) (PreH6 : (((@Zlength Int) (xs)) = n)) (PreH7 : (SSKBounds xs)) (PreH8 : ((0 : Int) <= right)) (PreH9 : (right < n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= (right + 1))) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 1001000)) (PreH14 : ((0 : Int) <= count)) (PreH15 : ((2 * count) <= (right * (right + 1)))) (PreH16 : (count = (subarray_sum_count (((@sublist Int) ((0 : Int)) (right) (xs))) (k)))) (PreH17 : (SSKWindow xs k left (right + 1) total)) ,
  ((2 * (count + ((right - left) + 1))) <= ((right + 1) * ((right + 1) + 1)))

noncomputable def subarray_sum_less_than_k_entail_wit_4_1_split_goal_3 : Prop :=
  forall (xs : (List Int)) (n : Int) (k : Int) (right : Int) (left : Int) (total : Int) (count : Int) ,
forall (PreH1 : (left > right)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : (1 < k)) (PreH5 : (k <= 1000000)) (PreH6 : (((@Zlength Int) (xs)) = n)) (PreH7 : (SSKBounds xs)) (PreH8 : ((0 : Int) <= right)) (PreH9 : (right < n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= (right + 1))) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 1001000)) (PreH14 : ((0 : Int) <= count)) (PreH15 : ((2 * count) <= (right * (right + 1)))) (PreH16 : (count = (subarray_sum_count (((@sublist Int) ((0 : Int)) (right) (xs))) (k)))) (PreH17 : (SSKWindow xs k left (right + 1) total)) ,
  (total < k)

noncomputable def subarray_sum_less_than_k_entail_wit_4_2 : Prop :=
  (
forall (xs : (List Int)) (a : Int) (n : Int) (k : Int) (right : Int) (left : Int) (total : Int) (count : Int) ,
forall (PreH1 : (total < k)) (PreH2 : (left <= right)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 50000)) (PreH5 : (1 < k)) (PreH6 : (k <= 1000000)) (PreH7 : (((@Zlength Int) (xs)) = n)) (PreH8 : (SSKBounds xs)) (PreH9 : ((0 : Int) <= right)) (PreH10 : (right < n)) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= (right + 1))) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= 1001000)) (PreH15 : ((0 : Int) <= count)) (PreH16 : ((2 * count) <= (right * (right + 1)))) (PreH17 : (count = (subarray_sum_count (((@sublist Int) ((0 : Int)) (right) (xs))) (k)))) (PreH18 : (SSKWindow xs k left (right + 1) total)) ,
  (intArray.full a n xs)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ (1 < k) ” &&
  “ (k <= 1000000) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (SSKBounds xs) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= (right + 1)) ” &&
  “ ((right + 1) <= n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total < k) ” &&
  “ ((0 : Int) <= (count + ((right - left) + 1))) ” &&
  “ ((2 * (count + ((right - left) + 1))) <= ((right + 1) * ((right + 1) + 1))) ” &&
  “ ((count + ((right - left) + 1)) = (subarray_sum_count (((@sublist Int) ((0 : Int)) ((right + 1)) (xs))) (k))) ” &&
  “ (SSKWindow xs k left (right + 1) total) ”
  &&  (intArray.full a n xs)
) ∨
(
forall (xs : (List Int)) (n : Int) (k : Int) (right : Int) (left : Int) (total : Int) (count : Int) ,
forall (PreH1 : (total < k)) (PreH2 : (left <= right)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 50000)) (PreH5 : (1 < k)) (PreH6 : (k <= 1000000)) (PreH7 : (((@Zlength Int) (xs)) = n)) (PreH8 : (SSKBounds xs)) (PreH9 : ((0 : Int) <= right)) (PreH10 : (right < n)) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= (right + 1))) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= 1001000)) (PreH15 : ((0 : Int) <= count)) (PreH16 : ((2 * count) <= (right * (right + 1)))) (PreH17 : (count = (subarray_sum_count (((@sublist Int) ((0 : Int)) (right) (xs))) (k)))) (PreH18 : (SSKWindow xs k left (right + 1) total)) ,
  TT && emp 
|--
  “ ((count + ((right - left) + 1)) = (subarray_sum_count (((@sublist Int) ((0 : Int)) ((right + 1)) (xs))) (k))) ” &&
  “ ((2 * (count + ((right - left) + 1))) <= ((right + 1) * ((right + 1) + 1))) ”
  &&  emp
)

noncomputable def subarray_sum_less_than_k_entail_wit_4_2_split_goal_1 : Prop :=
  forall (xs : (List Int)) (n : Int) (k : Int) (right : Int) (left : Int) (total : Int) (count : Int) ,
forall (PreH1 : (total < k)) (PreH2 : (left <= right)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 50000)) (PreH5 : (1 < k)) (PreH6 : (k <= 1000000)) (PreH7 : (((@Zlength Int) (xs)) = n)) (PreH8 : (SSKBounds xs)) (PreH9 : ((0 : Int) <= right)) (PreH10 : (right < n)) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= (right + 1))) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= 1001000)) (PreH15 : ((0 : Int) <= count)) (PreH16 : ((2 * count) <= (right * (right + 1)))) (PreH17 : (count = (subarray_sum_count (((@sublist Int) ((0 : Int)) (right) (xs))) (k)))) (PreH18 : (SSKWindow xs k left (right + 1) total)) ,
  ((count + ((right - left) + 1)) = (subarray_sum_count (((@sublist Int) ((0 : Int)) ((right + 1)) (xs))) (k)))

noncomputable def subarray_sum_less_than_k_entail_wit_4_2_split_goal_2 : Prop :=
  forall (xs : (List Int)) (n : Int) (k : Int) (right : Int) (left : Int) (total : Int) (count : Int) ,
forall (PreH1 : (total < k)) (PreH2 : (left <= right)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 50000)) (PreH5 : (1 < k)) (PreH6 : (k <= 1000000)) (PreH7 : (((@Zlength Int) (xs)) = n)) (PreH8 : (SSKBounds xs)) (PreH9 : ((0 : Int) <= right)) (PreH10 : (right < n)) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= (right + 1))) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= 1001000)) (PreH15 : ((0 : Int) <= count)) (PreH16 : ((2 * count) <= (right * (right + 1)))) (PreH17 : (count = (subarray_sum_count (((@sublist Int) ((0 : Int)) (right) (xs))) (k)))) (PreH18 : (SSKWindow xs k left (right + 1) total)) ,
  ((2 * (count + ((right - left) + 1))) <= ((right + 1) * ((right + 1) + 1)))

noncomputable def subarray_sum_less_than_k_return_wit_1 : Prop :=
  (
forall (xs : (List Int)) (a : Int) (n : Int) (k : Int) (left : Int) (right : Int) (total : Int) (count : Int) ,
forall (PreH1 : (right >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : (1 < k)) (PreH5 : (k <= 1000000)) (PreH6 : (((@Zlength Int) (xs)) = n)) (PreH7 : (SSKBounds xs)) (PreH8 : ((0 : Int) <= left)) (PreH9 : (left <= right)) (PreH10 : (right <= n)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total < k)) (PreH13 : ((0 : Int) <= count)) (PreH14 : ((2 * count) <= (right * (right + 1)))) (PreH15 : (count = (subarray_sum_count (((@sublist Int) ((0 : Int)) (right) (xs))) (k)))) (PreH16 : (SSKWindow xs k left right total)) ,
  (intArray.full a n xs)
|--
  “ (count = (subarray_sum_count (xs) (k))) ”
  &&  (intArray.full a n xs)
) ∨
(
forall (xs : (List Int)) (n : Int) (k : Int) (left : Int) (right : Int) (total : Int) (count : Int) ,
forall (PreH1 : (right >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : (1 < k)) (PreH5 : (k <= 1000000)) (PreH6 : (((@Zlength Int) (xs)) = n)) (PreH7 : (SSKBounds xs)) (PreH8 : ((0 : Int) <= left)) (PreH9 : (left <= right)) (PreH10 : (right <= n)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total < k)) (PreH13 : ((0 : Int) <= count)) (PreH14 : ((2 * count) <= (right * (right + 1)))) (PreH15 : (count = (subarray_sum_count (((@sublist Int) ((0 : Int)) (right) (xs))) (k)))) (PreH16 : (SSKWindow xs k left right total)) ,
  TT && emp 
|--
  “ (count = (subarray_sum_count (xs) (k))) ”
  &&  emp
)

noncomputable def subarray_sum_less_than_k_return_wit_1_split_goal_1 : Prop :=
  forall (xs : (List Int)) (n : Int) (k : Int) (left : Int) (right : Int) (total : Int) (count : Int) ,
forall (PreH1 : (right >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : (1 < k)) (PreH5 : (k <= 1000000)) (PreH6 : (((@Zlength Int) (xs)) = n)) (PreH7 : (SSKBounds xs)) (PreH8 : ((0 : Int) <= left)) (PreH9 : (left <= right)) (PreH10 : (right <= n)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total < k)) (PreH13 : ((0 : Int) <= count)) (PreH14 : ((2 * count) <= (right * (right + 1)))) (PreH15 : (count = (subarray_sum_count (((@sublist Int) ((0 : Int)) (right) (xs))) (k)))) (PreH16 : (SSKWindow xs k left right total)) ,
  (count = (subarray_sum_count (xs) (k)))

noncomputable def subarray_sum_less_than_k_return_wit_2 : Prop :=
  (
forall (xs : (List Int)) (a : Int) (n : Int) (k : Int) ,
forall (PreH1 : (k <= 1)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k <= 1000000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i xs (0 : Int))) ∧ ((Znth i xs (0 : Int)) <= 1000)))) ,
  (intArray.full a n xs)
|--
  “ ((0 : Int) = (subarray_sum_count (xs) (k))) ”
  &&  (intArray.full a n xs)
) ∨
(
forall (xs : (List Int)) (n : Int) (k : Int) ,
forall (PreH1 : (k <= 1)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k <= 1000000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i xs (0 : Int))) ∧ ((Znth i xs (0 : Int)) <= 1000)))) ,
  TT && emp 
|--
  “ ((0 : Int) = (subarray_sum_count (xs) (k))) ”
  &&  emp
)

noncomputable def subarray_sum_less_than_k_return_wit_2_split_goal_1 : Prop :=
  forall (xs : (List Int)) (n : Int) (k : Int) ,
forall (PreH1 : (k <= 1)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k <= 1000000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i xs (0 : Int))) ∧ ((Znth i xs (0 : Int)) <= 1000)))) ,
  ((0 : Int) = (subarray_sum_count (xs) (k)))

noncomputable def subarray_sum_less_than_k_partial_solve_wit_1 : Prop :=
  forall (xs : (List Int)) (a : Int) (n : Int) (k : Int) (left : Int) (right : Int) (total : Int) (count : Int) ,
forall (PreH1 : (right < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : (1 < k)) (PreH5 : (k <= 1000000)) (PreH6 : (((@Zlength Int) (xs)) = n)) (PreH7 : (SSKBounds xs)) (PreH8 : ((0 : Int) <= left)) (PreH9 : (left <= right)) (PreH10 : (right <= n)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total < k)) (PreH13 : ((0 : Int) <= count)) (PreH14 : ((2 * count) <= (right * (right + 1)))) (PreH15 : (count = (subarray_sum_count (((@sublist Int) ((0 : Int)) (right) (xs))) (k)))) (PreH16 : (SSKWindow xs k left right total)) ,
  (intArray.full a n xs)
|--
  “ (right < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ (1 < k) ” &&
  “ (k <= 1000000) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (SSKBounds xs) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= right) ” &&
  “ (right <= n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total < k) ” &&
  “ ((0 : Int) <= count) ” &&
  “ ((2 * count) <= (right * (right + 1))) ” &&
  “ (count = (subarray_sum_count (((@sublist Int) ((0 : Int)) (right) (xs))) (k))) ” &&
  “ (SSKWindow xs k left right total) ”
  &&  (((a + (right * sizeof(INT)))) # Int |-> ((Znth right xs (0 : Int))))
  ** (intArray.missing_i a right (0 : Int) n xs)

noncomputable def subarray_sum_less_than_k_partial_solve_wit_2 : Prop :=
  forall (xs : (List Int)) (a : Int) (n : Int) (k : Int) (right : Int) (left : Int) (total : Int) (count : Int) ,
forall (PreH1 : (total >= k)) (PreH2 : (left <= right)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 50000)) (PreH5 : (1 < k)) (PreH6 : (k <= 1000000)) (PreH7 : (((@Zlength Int) (xs)) = n)) (PreH8 : (SSKBounds xs)) (PreH9 : ((0 : Int) <= right)) (PreH10 : (right < n)) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= (right + 1))) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= 1001000)) (PreH15 : ((0 : Int) <= count)) (PreH16 : ((2 * count) <= (right * (right + 1)))) (PreH17 : (count = (subarray_sum_count (((@sublist Int) ((0 : Int)) (right) (xs))) (k)))) (PreH18 : (SSKWindow xs k left (right + 1) total)) ,
  (intArray.full a n xs)
|--
  “ (total >= k) ” &&
  “ (left <= right) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ (1 < k) ” &&
  “ (k <= 1000000) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (SSKBounds xs) ” &&
  “ ((0 : Int) <= right) ” &&
  “ (right < n) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= (right + 1)) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 1001000) ” &&
  “ ((0 : Int) <= count) ” &&
  “ ((2 * count) <= (right * (right + 1))) ” &&
  “ (count = (subarray_sum_count (((@sublist Int) ((0 : Int)) (right) (xs))) (k))) ” &&
  “ (SSKWindow xs k left (right + 1) total) ”
  &&  (((a + (left * sizeof(INT)))) # Int |-> ((Znth left xs (0 : Int))))
  ** (intArray.missing_i a left (0 : Int) n xs)


structure VC_Correct : Type where
  proof_of_subarray_sum_less_than_k_safety_wit_1 : subarray_sum_less_than_k_safety_wit_1
  proof_of_subarray_sum_less_than_k_safety_wit_2 : subarray_sum_less_than_k_safety_wit_2
  proof_of_subarray_sum_less_than_k_safety_wit_3 : subarray_sum_less_than_k_safety_wit_3
  proof_of_subarray_sum_less_than_k_safety_wit_4 : subarray_sum_less_than_k_safety_wit_4
  proof_of_subarray_sum_less_than_k_safety_wit_5 : subarray_sum_less_than_k_safety_wit_5
  proof_of_subarray_sum_less_than_k_safety_wit_6 : subarray_sum_less_than_k_safety_wit_6
  proof_of_subarray_sum_less_than_k_safety_wit_9 : subarray_sum_less_than_k_safety_wit_9
  proof_of_subarray_sum_less_than_k_safety_wit_10 : subarray_sum_less_than_k_safety_wit_10
  proof_of_subarray_sum_less_than_k_safety_wit_11 : subarray_sum_less_than_k_safety_wit_11
  proof_of_subarray_sum_less_than_k_safety_wit_12 : subarray_sum_less_than_k_safety_wit_12
  proof_of_subarray_sum_less_than_k_safety_wit_13 : subarray_sum_less_than_k_safety_wit_13
  proof_of_subarray_sum_less_than_k_safety_wit_14 : subarray_sum_less_than_k_safety_wit_14
  proof_of_subarray_sum_less_than_k_safety_wit_15 : subarray_sum_less_than_k_safety_wit_15
  proof_of_subarray_sum_less_than_k_safety_wit_16 : subarray_sum_less_than_k_safety_wit_16
  proof_of_subarray_sum_less_than_k_safety_wit_17 : subarray_sum_less_than_k_safety_wit_17
  proof_of_subarray_sum_less_than_k_safety_wit_18 : subarray_sum_less_than_k_safety_wit_18
  proof_of_subarray_sum_less_than_k_safety_wit_19 : subarray_sum_less_than_k_safety_wit_19
  proof_of_subarray_sum_less_than_k_partial_solve_wit_1 : subarray_sum_less_than_k_partial_solve_wit_1
  proof_of_subarray_sum_less_than_k_partial_solve_wit_2 : subarray_sum_less_than_k_partial_solve_wit_2
  proof_of_subarray_sum_less_than_k_safety_wit_7 : subarray_sum_less_than_k_safety_wit_7
  proof_of_subarray_sum_less_than_k_safety_wit_8 : subarray_sum_less_than_k_safety_wit_8
  proof_of_subarray_sum_less_than_k_entail_wit_1 : subarray_sum_less_than_k_entail_wit_1
  proof_of_subarray_sum_less_than_k_entail_wit_2 : subarray_sum_less_than_k_entail_wit_2
  proof_of_subarray_sum_less_than_k_entail_wit_3 : subarray_sum_less_than_k_entail_wit_3
  proof_of_subarray_sum_less_than_k_entail_wit_4_1 : subarray_sum_less_than_k_entail_wit_4_1
  proof_of_subarray_sum_less_than_k_entail_wit_4_2 : subarray_sum_less_than_k_entail_wit_4_2
  proof_of_subarray_sum_less_than_k_return_wit_1 : subarray_sum_less_than_k_return_wit_1
  proof_of_subarray_sum_less_than_k_return_wit_2 : subarray_sum_less_than_k_return_wit_2

end SimpleC.EE.LLM_bench.Algorithms.subarray_sum_less_than_k.subarray_sum_less_than_k_goal
